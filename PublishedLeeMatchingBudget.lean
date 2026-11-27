module

public import Mathlib

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical

/-- A bound for the potential at the start of the simultaneous matching step,
in terms of pool order, maximum pairwise overlap, and maximum vertex incidence. -/
theorem matching_budget_of_overlap {I V : Type*} [Fintype V]
    (steps : Finset I) (A : I → Finset V) {K L r : ℕ} (hK : 0 < K)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsize : ∀ i ∈ steps, ((A i).card : ℝ) ≤ a)
    (hoverlap : ∀ i ∈ steps, ∀ j ∈ steps, i ≠ j → ((A i ∩ A j).card : ℝ) ≤ b)
    (hmultiplicity : ∀ v, (steps.filter fun i => v ∈ A i).card ≤ r)
    (h : ((steps.card : ℝ) * Fintype.card V) * Real.exp ((a + b*r)/K) < (2 : ℝ)^L) :
    (∑ j ∈ steps ×ˢ (univ : Finset V), ∏ i ∈ steps,
      (1 + if j.2 ∈ A i ∧ j.2 ∈ A j.1 then ((A i ∩ A j.1).card : ℝ) / K else 0)) < (2 : ℝ)^L := by
  let p (j : I × V) (i : I) : ℝ :=
    if j.2 ∈ A i ∧ j.2 ∈ A j.1 then ((A i ∩ A j.1).card : ℝ) / K else 0
  have hKr : 0 < (K : ℝ) := by exact_mod_cast hK
  have hsum (j : I × V) (hj : j ∈ steps ×ˢ (univ : Finset V)) :
      ∑ i ∈ steps, p j i ≤ (a + b*r)/K := by
    have hj₁ := (mem_product.mp hj).1
    let u (i : I) : ℝ := if i = j.1 then a/K else 0
    let v (i : I) : ℝ := if j.2 ∈ A i then b/K else 0
    have hu : ∑ i ∈ steps, u i = a/K := by simp [u,hj₁]
    have hv : ∑ i ∈ steps, v i ≤ r * (b/K) := by
      change (∑ i ∈ steps, if j.2 ∈ A i then b/K else 0) ≤ _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmultiplicity j.2) (by positivity)
    have hp (i : I) (hi : i ∈ steps) : p j i ≤ u i + v i := by
      have hnonneg : 0 ≤ v i := by dsimp [v]; split_ifs <;> positivity
      by_cases hi' : i = j.1
      · subst i
        have hpa : p j j.1 ≤ a/K := by
          dsimp [p]
          split_ifs
          · simpa only [inter_self] using div_le_div_of_nonneg_right (hsize j.1 hj₁) hKr.le
          · positivity
        exact hpa.trans (by simpa only [u,if_pos rfl] using le_add_of_nonneg_right hnonneg)
      · dsimp [p,u,v]
        split_ifs with hc hc'
        · exact (div_le_div_of_nonneg_right (hoverlap i hi j.1 hj₁ hi') hKr.le).trans (by linarith)
        · exact (hc' hc.1).elim
        · positivity
        · norm_num
    calc
      _ ≤ ∑ i ∈ steps, (u i + v i) := sum_le_sum hp
      _ ≤ a/K + r*(b/K) := by rw [sum_add_distrib,hu]; exact add_le_add_right hv _
      _ = _ := by ring
  calc
    _ ≤ ∑ j ∈ steps ×ˢ (univ : Finset V), Real.exp ((a+b*r)/K) := by
      apply sum_le_sum
      intro j hj
      exact (Real.prod_one_add_le_exp_sum _ (fun i => by
        change 0 ≤ p j i
        dsimp [p]
        split_ifs <;> positivity)).trans
        (Real.exp_le_exp.mpr (hsum j hj))
    _ = ((steps.card : ℝ) * Fintype.card V) * Real.exp ((a+b*r)/K) := by
      simp [nsmul_eq_mul,card_product,Nat.cast_mul]
    _ < _ := h

end DLP.Published.Lee

#print axioms DLP.Published.Lee.matching_budget_of_overlap
