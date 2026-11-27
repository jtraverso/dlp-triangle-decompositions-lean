module

public import Mathlib

@[expose] public section

/-! Rounding for the boundary construction in DLP §4.3. The vertices left
after rounding the five parts down are universal and carry positive charge. -/

namespace DLP.Published.Outer

/-- Ordered edge value of the five core parts, with internal degree `r`
in the three parts of size `u`, and `k` universal vertices. -/
def edgeValue (u v r k : ℝ) : ℝ :=
  12 * v * u - 12 * u^2 - 4 * v^2 + 12 * u * r +
    8 * k * (3*u + 2*v) + 4 * k * (k - 1)

theorem edgeValue_le {u v r k n : ℝ} (hu : 0 ≤ u) (hun : u ≤ n)
    (hn : 0 ≤ n) (hk : 0 ≤ k) (hk5 : k ≤ 5) (horder : 3*u + 2*v + k = n)
    (hr : r ≤ max (u-v) 0 + 1) : edgeValue u v r k ≤ -v^2 + 52*n := by
  have hbulk : 12*v*u - 12*u^2 - 4*v^2 + 12*u*max (u-v) 0 ≤ -v^2 := by
    by_cases h : u ≤ v
    · rw [max_eq_right (sub_nonpos.mpr h)]
      nlinarith [sq_nonneg (u-v/2)]
    · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
      nlinarith [sq_nonneg v]
  have hru := mul_le_mul_of_nonneg_left hr (show 0 ≤ 12*u by positivity)
  have hk' := mul_le_mul_of_nonneg_right hk5 hn
  have horder' : 8*k*(3*u+2*v+k) = 8*k*n := by rw [horder]
  unfold edgeValue
  nlinarith

set_option maxHeartbeats 800000 in
/-- Arbitrarily large integer part sizes on the real-parameter boundary,
with a feasible even internal degree and negative ordered edge value. -/
theorem rounded_parts {d₁ d₂ : ℝ} (h₁ : 0 < d₁) (h₄ : d₁ ≤ 1/4)
    (hline : 2*d₁ + 3*d₂ = 1) (N : ℕ) :
    ∃ n u v r k : ℕ, N ≤ n ∧ 3*u + 2*v + k = n ∧
      2 ≤ u ∧ 2 ≤ v ∧ k ≤ 5 ∧ (u : ℝ) ≤ d₂*n ∧ (v : ℝ) ≤ d₁*n ∧
      u-v ≤ r ∧ r < u ∧ Even r ∧ edgeValue u v r k < 0 := by
  have h₂ : 0 < d₂ := by linarith
  have h₆ : (1 / 6 : ℝ) ≤ d₂ := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max (N : ℝ) (max 12 (max (2/d₁) (208/d₁^2))))
  have hN : N ≤ n := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hn).le
  have hn' : max (12 : ℝ) (max (2/d₁) (208/d₁^2)) < n := (le_max_right _ _).trans_lt hn
  have hn12 : (12 : ℝ) < n := (le_max_left _ _).trans_lt hn'
  have hn'' : max (2/d₁) (208/d₁^2) < (n : ℝ) := (le_max_right _ _).trans_lt hn'
  have hdn : (2 : ℝ) < (n : ℝ)*d₁ :=
    (div_lt_iff₀ h₁).mp ((le_max_left _ _).trans_lt hn'')
  have hdn' : (208 : ℝ) < (n : ℝ)*d₁^2 :=
    (div_lt_iff₀ (by positivity : 0 < d₁^2)).mp ((le_max_right _ _).trans_lt hn'')
  have hnpos : (0 : ℝ) < n := by linarith
  let u := ⌊d₂*(n : ℝ)⌋₊
  let v := ⌊d₁*(n : ℝ)⌋₊
  let k := n - (3*u + 2*v)
  let r := 2*((u-v+1)/2)
  have hu : (u : ℝ) ≤ d₂*n := Nat.floor_le (by positivity)
  have hv : (v : ℝ) ≤ d₁*n := Nat.floor_le (by positivity)
  have hu' : d₂*(n : ℝ) < (u : ℝ)+1 := Nat.lt_floor_add_one _
  have hv' : d₁*(n : ℝ) < (v : ℝ)+1 := Nat.lt_floor_add_one _
  have hline' : 3*(d₂*(n : ℝ)) + 2*(d₁*(n : ℝ)) = n := by nlinarith [congrArg (fun x => x*(n : ℝ)) hline]
  have hparts : 3*u + 2*v ≤ n := by
    have h : 3*(u : ℝ) + 2*(v : ℝ) ≤ n := by linarith
    exact_mod_cast h
  have horder : 3*u + 2*v + k = n := by dsimp [k]; omega
  have horder' : 3*(u : ℝ) + 2*(v : ℝ) + k = n := by exact_mod_cast horder
  have hk : k ≤ 5 := by
    have h : (k : ℝ) ≤ 5 := by linarith
    exact_mod_cast h
  have hv₂ : 2 ≤ v := Nat.le_floor (by norm_num at *; linarith)
  have hu₂ : 2 ≤ u := by
    apply Nat.le_floor
    change (2 : ℝ) ≤ d₂ * n
    linarith [mul_le_mul_of_nonneg_right h₆ hnpos.le]
  have hr₁ : u-v ≤ r := by dsimp [r]; omega
  have hr₂ : r ≤ u-v+1 := by dsimp [r]; omega
  have hr₃ : r < u := by omega
  have hreven : Even r := ⟨(u-v+1)/2, by dsimp [r]; omega⟩
  have hr' : (r : ℝ) ≤ max ((u : ℝ)-(v : ℝ)) 0 + 1 := by
    by_cases huv : v ≤ u
    · rw [max_eq_left (sub_nonneg.mpr (by exact_mod_cast huv)), ← Nat.cast_sub huv]
      exact_mod_cast hr₂
    · rw [max_eq_right (sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge huv)))]
      have hrb : r ≤ 1 := by omega
      exact_mod_cast hrb
  have hvlo : d₁*n/2 ≤ (v : ℝ) := by nlinarith
  have hvsq : 52*(n : ℝ) < (v : ℝ)^2 := by
    have hc : (d₁*(n : ℝ)/2)^2 ≤ (v : ℝ)^2 := by
      have hp := mul_nonneg (sub_nonneg.mpr hvlo) (show 0 ≤ (v : ℝ)+d₁*n/2 by positivity)
      nlinarith
    have hnineq := mul_lt_mul_of_pos_right hdn' hnpos
    nlinarith only [hnineq, hc]
  have hle := edgeValue_le (u := u) (v := v) (r := r) (k := k) (n := n)
    (by positivity) (by exact_mod_cast show u ≤ n by omega) hnpos.le (by positivity)
    (by exact_mod_cast hk) horder' hr'
  exact ⟨n, u, v, r, k, hN, horder, hu₂, hv₂, hk, hu, hv, hr₁, hr₃, hreven, by linarith⟩

end DLP.Published.Outer

#print axioms DLP.Published.Outer.edgeValue_le
#print axioms DLP.Published.Outer.rounded_parts
