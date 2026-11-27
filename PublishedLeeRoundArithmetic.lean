module

public import Mathlib

@[expose] public section

noncomputable section
namespace DLP.Published.Lee

set_option maxHeartbeats 1400000 in
/-- Translate the rounding windows for the two matching budgets and the
degree caps into the scalar inequalities of one homogeneous cover-down round. -/
theorem cover_round_arithmetic {n m μ θ : ℝ} (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hθ : 0 ≤ θ) {d r Q K L : ℕ}
    (herror : θ*n ≤ μ^2*m/100) (hd : (d : ℝ) ≤ μ^2*m/10000)
    (hnd : n*d ≤ (μ^2*m)^2/100000) (hr : (r : ℝ) ≤ 3*μ*n)
    (hQ₀ : μ^2*m/2000 ≤ Q) (hQ₁ : (Q : ℝ) ≤ μ^2*m/1000)
    (hK₀ : μ*m/200 ≤ K) (hK₁ : (K : ℝ) ≤ μ*m/100) (hL₁ : (L : ℝ) ≤ μ*m/100) :
    let u := μ*m + θ*n
    let b := μ^2*m + θ*n
    n*d + (Q : ℝ)*(2*(d+2*(Q : ℝ))) < Q*((69/100 : ℝ)*μ^2*m) ∧
    (u+d)/2 + L + ((K-1 : ℕ) : ℝ) + (2*d+2*Q : ℕ) ≤ (69/100 : ℝ)*μ*m ∧
    ((u+d) + (b+2*d)*((r+d : ℕ) : ℝ))/K ≤ 400+1600*μ^2*n ∧
    ((r+d : ℕ) : ℝ) ≤ 4*μ*n := by
  let a := μ*m
  let z := μ^2*m
  let v := μ*n
  have ha : 0 < a := by dsimp [a]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hza : z ≤ a := by
    have h := mul_le_mul_of_nonneg_left hμ1 hμ.le
    simpa only [z,a,pow_two,mul_one] using mul_le_mul_of_nonneg_right h hm.le
  have hav : a ≤ v := mul_le_mul_of_nonneg_left hmn hμ.le
  have hKpos : 0 < (K : ℝ) := (by positivity : 0 < a/200).trans_le hK₀
  have hQpos : 0 < (Q : ℝ) := (by positivity : 0 < z/2000).trans_le hQ₀
  have hcross : 2*(d+2*(Q : ℝ)) ≤ z/100 := by
    change (d : ℝ) ≤ z/10000 at hd
    change (Q : ℝ) ≤ z/1000 at hQ₁
    linarith only [hd,hQ₁,hz]
  have hhnd : n*(d : ℝ) ≤ (Q : ℝ)*z/50 := by
    have hh := mul_le_mul_of_nonneg_right hQ₀ hz.le
    change z/2000*z ≤ (Q : ℝ)*z at hh
    change n*(d : ℝ) ≤ z^2/100000 at hnd
    nlinarith only [hnd,hh]
  have hbu : μ*m + θ*n + d ≤ 2*a := by
    change θ*n ≤ z/100 at herror
    change (d : ℝ) ≤ z/10000 at hd
    change a + θ*n + d ≤ 2*a
    linarith only [herror,hd,hza,ha]
  have hbb : μ^2*m + θ*n + 2*(d : ℝ) ≤ 2*z := by
    change θ*n ≤ z/100 at herror
    change (d : ℝ) ≤ z/10000 at hd
    change z + θ*n + 2*(d : ℝ) ≤ 2*z
    linarith only [herror,hd,hz]
  have hbr : ((r+d : ℕ) : ℝ) ≤ 4*v := by
    change (d : ℝ) ≤ z/10000 at hd
    have hr' : (r : ℝ) ≤ 3*v := by simpa only [v,mul_assoc] using hr
    push_cast
    linarith only [hr',hd,hza,hav,hv]
  refine ⟨?_,?_,?_,by simpa only [v,mul_assoc] using hbr⟩
  · have hh := mul_le_mul_of_nonneg_left hcross hQpos.le
    have hp := mul_pos hQpos hz
    have ht : n*(d : ℝ) + (Q : ℝ)*(2*(d+2*(Q : ℝ))) < Q*((69/100 : ℝ)*z) :=
      by nlinarith only [hh,hhnd,hp]
    simpa only [z,mul_assoc] using ht
  · have he : (69/100 : ℝ)*a = (69/100 : ℝ)*μ*m := by simp only [a,mul_assoc]
    rw [← he]
    change (a+θ*n+d)/2 + L + ((K-1 : ℕ) : ℝ) + (2*d+2*Q : ℕ) ≤ (69/100 : ℝ)*a
    have hk : (((K-1 : ℕ)) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K 1
    push_cast
    change θ*n ≤ z/100 at herror
    change (d : ℝ) ≤ z/10000 at hd
    change (K : ℝ) ≤ a/100 at hK₁
    change (L : ℝ) ≤ a/100 at hL₁
    linarith only [hcross,hza,herror,hd,hk,hK₁,hL₁,ha]
  · apply (div_le_iff₀ hKpos).mpr
    have hprod := mul_le_mul hbb hbr (by positivity) (by positivity : 0 ≤ 2*z)
    have haK : 2*a ≤ (K : ℝ)*400 := by
      change a/200 ≤ (K : ℝ) at hK₀
      linarith only [hK₀]
    have hzK : 2*z*(4*v) ≤ (K : ℝ)*(1600*μ^2*n) := by
      have hh := mul_le_mul_of_nonneg_right hK₀ (show 0 ≤ 1600*μ^2*n by positivity)
      dsimp [a,z,v] at hh ⊢
      nlinarith only [hh]
    nlinarith only [hbu,hprod,haK,hzK]

end DLP.Published.Lee

#print axioms DLP.Published.Lee.cover_round_arithmetic
