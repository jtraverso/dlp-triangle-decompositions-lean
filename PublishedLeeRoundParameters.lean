module

public import PublishedLeeRoundArithmetic
public import PublishedLeeLinearBudgets

@[expose] public section

noncomputable section
namespace DLP.Published.Lee

/-- Integer caps and the scalar bounds for a cover-down round of parent
order `n` and child order `m`. -/
structure CoverRoundNumbers (n m ρ μ θ η : ℝ) where
  r : ℕ
  d : ℕ
  centers : ℕ
  spread : ℕ
  capacity : ℕ
  error_le : θ*n ≤ μ^2*m/100
  sampling_budget : 8*(n+1)^2*Real.exp (-(θ^2*n/8)) < 1
  incidence_le : (μ+θ)*n ≤ r
  leave_le : η*n ≤ d
  spread_pos : 0 < spread
  seed_loss_le : m + max (μ*m+θ*n) (r : ℝ) ≤ 3*ρ*n
  center_budget : n*d + (centers : ℝ)*(2*(d+2*(centers : ℝ))) < centers*((69/100 : ℝ)*μ^2*m)
  matching_slack : (μ*m+θ*n+d)/2 + capacity + ((spread-1 : ℕ) : ℝ) + (2*d+2*centers : ℕ) ≤
    (69/100 : ℝ)*μ*m
  matching_budget : (n+1)^2 *
    Real.exp (((μ*m+θ*n+d) + (μ^2*m+θ*n+2*d)*((r+d : ℕ) : ℝ))/spread) < (2 : ℝ)^capacity
  loss_le : ((r+d : ℕ) : ℝ) ≤ 4*μ*n

private theorem nat_floor_window {x : ℝ} (hx : 2 ≤ x) : x/2 ≤ (⌊x⌋₊ : ℝ) ∧ (⌊x⌋₊ : ℝ) ≤ x :=
  ⟨by linarith [Nat.lt_floor_add_one x],Nat.floor_le (by linarith)⟩

set_option maxHeartbeats 2200000 in
/-- All scalar bounds of a homogeneous round hold uniformly at large orders
when the child stays within the fixed vortex size window. -/
theorem eventually_cover_round_numbers {ρ μ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hμ : 0 < μ) (hμρ : μ ≤ ρ/10^8) :
    ∃ θ η : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℝ, ρ*(n : ℝ)/2 ≤ m → m ≤ 2*ρ*n → m ≤ n →
        Nonempty (CoverRoundNumbers n m ρ μ θ η) := by
  have hμ1 : μ ≤ 1 := by linarith only [hμρ,hρ1]
  have hρμ := mul_le_mul_of_nonneg_left hρ1 hμ.le
  have hμsq : μ^2 ≤ μ := by
    simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left hμ1 hμ.le
  have hz : μ^2*ρ ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left hρ1 (sq_nonneg μ)).trans (by linarith)
  let θ := μ^2*ρ/1000
  let η := μ^4*ρ^2/10^10
  let c := μ*ρ/2000
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hθμ : θ ≤ μ := by
    have hh := mul_le_mul_of_nonneg_left hρ1 (sq_nonneg μ)
    dsimp [θ]
    linarith only [hh,hμsq,hμ]
  have hη1 : η ≤ 1 := by
    have hh := mul_le_mul (pow_le_one₀ hμ.le hμ1 : μ^4 ≤ 1)
      (pow_le_one₀ hρ.le hρ1 : ρ^2 ≤ 1) (sq_nonneg ρ) (by norm_num : (0:ℝ) ≤ 1)
    dsimp [η]
    linarith
  obtain ⟨N₁,hN₁⟩ := eventually_linear_exp_budget (c := θ^2/8) (A := 8) (by positivity) (by norm_num)
  obtain ⟨N₂,hN₂⟩ := eventual_matching_exp_budget (A := 1) hc (by norm_num)
  obtain ⟨N₃,hN₃⟩ := exists_nat_gt (max (1/η) (max (8000/(μ^2*ρ)) (10^6/(μ*ρ))))
  refine ⟨θ,η,hθ,hθμ.trans hμ1,hη,hη1,max N₁ (max N₂ N₃),?_⟩
  intro n hn m hlo hhi hmn
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₃ : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hbig := hN₃.trans_le (show (N₃:ℝ) ≤ n by exact_mod_cast hn₃)
  have hηn : 1 ≤ η*(n:ℝ) := by
    have h := (div_lt_iff₀ hη).mp ((le_max_left _ _).trans_lt hbig)
    linarith only [h]
  have hmusqρn : 8000 ≤ μ^2*ρ*(n:ℝ) := by
    have h := (div_lt_iff₀ (show 0 < μ^2*ρ by positivity)).mp
      ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hbig))
    linarith only [h]
  have hμρn : 10^6 ≤ μ*ρ*(n:ℝ) := by
    have h := (div_lt_iff₀ (show 0 < μ*ρ by positivity)).mp
      ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hbig))
    linarith only [h]
  have hnpos : (0 : ℝ) < n := by
    by_contra! hnpos
    have h := mul_nonpos_of_nonneg_of_nonpos hη.le hnpos
    linarith only [hηn,h]
  have hm : 0 < m := (by positivity : 0 < ρ*(n:ℝ)/2).trans_le hlo
  have hθerr : θ*n ≤ μ^2*m/100 := by
    have h := mul_le_mul_of_nonneg_left hlo (sq_nonneg μ)
    dsimp [θ]
    nlinarith only [h,show 0 ≤ μ^2*m by positivity]
  have hμn : 1 ≤ μ*(n:ℝ) := by
    have h := mul_le_mul_of_nonneg_right hρμ hnpos.le
    nlinarith only [h,hμρn]
  have hpowm : 4000 ≤ μ^2*m := by
    have h := mul_le_mul_of_nonneg_left hlo (sq_nonneg μ)
    nlinarith only [h,hmusqρn]
  have hμm : 4000 ≤ μ*m := hpowm.trans (mul_le_mul_of_nonneg_right hμsq hm.le)
  let r := ⌈2*μ*(n:ℝ)⌉₊
  let d := ⌈η*(n:ℝ)⌉₊
  let Q := ⌊μ^2*m/1000⌋₊
  let K := ⌊μ*m/100⌋₊
  have hr : (r : ℝ) ≤ 3*μ*n := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 2*μ*(n:ℝ) by positivity)
    dsimp [r]
    linarith only [h,hμn]
  have hd : (d : ℝ) ≤ 2*η*n := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ η*(n:ℝ) by positivity)
    dsimp [d]
    linarith only [h,hηn]
  have hQ := nat_floor_window (x := μ^2*m/1000) (by linarith only [hpowm])
  have hK := nat_floor_window (x := μ*m/100) (by linarith only [hμm])
  have hQlo : μ^2*m/2000 ≤ (Q : ℝ) := by dsimp [Q]; linarith only [hQ.1]
  have hKlo : μ*m/200 ≤ (K : ℝ) := by dsimp [K]; linarith only [hK.1]
  have hKpos : 0 < K := by exact_mod_cast (by positivity : (0:ℝ)<μ*m/200).trans_le hKlo
  have hdn : (d : ℝ) ≤ μ^2*m/10000 := by
    have hh := mul_le_mul_of_nonneg_left hlo (show 0 ≤ μ^4*ρ by positivity)
    have hz' := mul_le_mul_of_nonneg_right hz (show 0 ≤ μ^2*m by positivity)
    dsimp [η] at hd
    nlinarith only [hd,hh,hz',show 0 ≤ μ^2*m by positivity]
  have hnd : (n : ℝ)*d ≤ (μ^2*m)^2/100000 := by
    have hs : (ρ*(n:ℝ))^2 ≤ (2*m)^2 := pow_le_pow_left₀ (by positivity) (by linarith only [hlo]) _
    have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*μ^4/10^10 by positivity)
    have hd' := mul_le_mul_of_nonneg_left hd hnpos.le
    dsimp [η] at hd'
    nlinarith only [hh,hd',sq_nonneg (μ^2*m)]
  obtain ⟨hcenter,hslack,hbudget,hloss⟩ := cover_round_arithmetic hnpos hm hmn hμ hμ1 hθ.le
    hθerr hdn hnd hr hQlo hQ.2 hKlo hK.2 hK.2
  have hlog : 400+1600*μ^2*(n:ℝ)+c*n ≤ (K : ℝ)*Real.log 2 := by
    have hlog₂ : (1/2:ℝ) ≤ Real.log 2 := (by norm_num : (1/2:ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le
    have hlast := mul_le_mul_of_nonneg_left hlog₂ (show (0:ℝ) ≤ K by positivity)
    have hmlo := mul_le_mul_of_nonneg_left hlo hμ.le
    have hrate := mul_le_mul_of_nonneg_left hμρ (show 0 ≤ 1600*μ*(n:ℝ) by positivity)
    dsimp [c]
    nlinarith only [hlast,hmlo,hrate,hKlo,hμρn]
  have hcap : (μ+θ)*(n:ℝ) ≤ r := by
    have h := mul_le_mul_of_nonneg_right (show μ+θ ≤ 2*μ by linarith only [hθμ]) hnpos.le
    exact h.trans (Nat.le_ceil _)
  have hseed : m + max (μ*m+θ*n) (r:ℝ) ≤ 3*ρ*n := by
    have hu : μ*m+θ*n ≤ 3*μ*n := by
      linarith only [mul_le_mul_of_nonneg_left hmn hμ.le, mul_le_mul_of_nonneg_right hθμ hnpos.le,
        show 0 ≤ μ*(n:ℝ) by positivity]
    have hmax := max_le hu hr
    have hrate := mul_le_mul_of_nonneg_right hμρ hnpos.le
    nlinarith only [hhi,hmax,hrate,show 0 ≤ ρ*(n:ℝ) by positivity]
  refine ⟨⟨r,d,Q,K,K,hθerr,?_,hcap,Nat.le_ceil _,hKpos,hseed,hcenter,hslack,?_,hloss⟩⟩
  · simpa only [div_mul_eq_mul_div] using hN₁ n hn₁
  · have h := hN₂ n hn₂ _ K ((add_le_add_left hbudget (c*n)).trans hlog)
    simpa only [one_mul] using h

end DLP.Published.Lee

#print axioms DLP.Published.Lee.eventually_cover_round_numbers
