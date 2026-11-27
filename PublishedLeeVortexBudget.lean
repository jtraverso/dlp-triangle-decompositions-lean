module

public import DLP.Complex

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Filter
open scoped Topology

def vortexTolerance (n : ℕ) : ℝ := (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹

theorem vortexTolerance_pos {n : ℕ} (hn : 0 < n) : 0 < vortexTolerance n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold vortexTolerance
  positivity

theorem eventually_vortexTolerance_le {a : ℝ} (ha : 0 < a) :
    ∃ N : ℕ, ∀ n ≥ N, vortexTolerance n ≤ a := by
  have hroot : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have ht : Tendsto vortexTolerance atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hroot
  exact eventually_atTop.mp ((ht.eventually (eventually_lt_nhds ha)).mono fun _ h => h.le)

theorem vortexTolerance_double {m t : ℕ} (ht : 0 < t) (hmt : 16*t ≤ m) :
    2 * vortexTolerance m ≤ vortexTolerance t := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hmt' : 16 * (t : ℝ) ≤ m := by exact_mod_cast hmt
  have hm' : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hmt'
  have h4 : 4 * Real.sqrt (t : ℝ) ≤ Real.sqrt (m : ℝ) := by
    calc
      4 * Real.sqrt (t : ℝ) = Real.sqrt (16 * (t : ℝ)) := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16)]; norm_num
      _ ≤ _ := Real.sqrt_le_sqrt hmt'
  have h2 : 2 * Real.sqrt (Real.sqrt (t : ℝ)) ≤ Real.sqrt (Real.sqrt (m : ℝ)) := by
    calc
      2 * Real.sqrt (Real.sqrt (t : ℝ)) = Real.sqrt (4 * Real.sqrt (t : ℝ)) := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
        norm_num
      _ ≤ _ := Real.sqrt_le_sqrt h4
  calc
    2 * vortexTolerance m = 2 / Real.sqrt (Real.sqrt (m : ℝ)) := by simp [vortexTolerance, div_eq_mul_inv]
    _ ≤ 1 / Real.sqrt (Real.sqrt (t : ℝ)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      simpa only [one_mul] using h2
    _ = vortexTolerance t := one_div _

private theorem tolerance_sq_card {n : ℕ} (hn : 0 < n) :
    vortexTolerance n ^ 2 * (n : ℝ) = Real.sqrt (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := Real.sq_sqrt hn'.le
  have hr : 0 < Real.sqrt (n : ℝ) := by positivity
  rw [vortexTolerance, inv_pow, Real.sq_sqrt hr.le]
  field_simp [hr.ne']
  nlinarith only [hs]

/-- The probability budget for all ordered pairs goes below one uniformly
even when the tolerance decreases as the inverse fourth root of the order. -/
theorem eventually_vortex_budget {α q : ℝ} (hα : 0 < α) (hq : 0 < q) :
    ∃ N : ℕ, ∀ n ≥ N, ((n : ℝ)^2+2) *
      Real.exp (-(vortexTolerance n ^ 2 * α^2 * q^2 / 4 * n)) < 1 := by
  let c := α^2*q^2/4
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 : ℝ) (2160/c^6))
  refine ⟨N, fun n hn => ?_⟩
  have hN' : max (1 : ℝ) (2160/c^6) < (n : ℝ) :=
    hN.trans_le (by exact_mod_cast hn)
  have hn1 : (1 : ℝ) < n := (le_max_left _ _).trans_lt hN'
  have hn' : (0 : ℝ) < n := by linarith
  have hn0 : 0 < n := by exact_mod_cast hn'
  have hbound : (2160 : ℝ) < (n : ℝ)*c^6 :=
    (div_lt_iff₀ (pow_pos hc _)).mp ((le_max_right _ _).trans_lt hN')
  have hpoly : (n : ℝ)^2 + 2 < c^6 * (n : ℝ)^3 / 720 := by
    have hscale := mul_lt_mul_of_pos_right hbound (pow_pos hn' 2)
    have hsq : (1 : ℝ) ≤ (n : ℝ)^2 := by nlinarith [mul_nonneg hn'.le (sub_nonneg.mpr hn1.le)]
    nlinarith only [hscale, hsq]
  have hterm : c^6*(n:ℝ)^3/720 ≤ Real.exp (c*Real.sqrt (n:ℝ)) := by
    have h := Real.pow_div_factorial_le_exp (x := c * Real.sqrt (n:ℝ)) (by positivity) 6
    rw [mul_pow, show (Real.sqrt (n:ℝ))^6 = (n:ℝ)^3 by
      rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Real.sq_sqrt hn'.le]] at h
    norm_num at h
    exact h
  have hexp : vortexTolerance n ^ 2 * α^2 * q^2 / 4 * (n:ℝ) = c * Real.sqrt (n:ℝ) := by
    rw [← tolerance_sq_card hn0]
    dsimp [c]
    ring
  rw [hexp, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_lt_one (Real.exp_pos _)).mpr (hpoly.trans_le hterm)

end DLP.Published.Lee

#print axioms DLP.Published.Lee.eventually_vortexTolerance_le
#print axioms DLP.Published.Lee.vortexTolerance_double
#print axioms DLP.Published.Lee.eventually_vortex_budget
