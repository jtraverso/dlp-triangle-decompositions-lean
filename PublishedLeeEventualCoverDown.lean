module

public import PublishedLeeDensityRound
public import PublishedLeeRoundParameters

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical TypedTriangle

set_option maxHeartbeats 1600000 in
/-- The homogeneous cover-down step at all sufficiently large orders. The
child receives the entire leave and the grandchild keeps its internal edges. -/
theorem eventual_cover_down {ρ μ : ℝ} (hρ : 0 < ρ) (hρsmall : ρ ≤ 1/10000)
    (hμ : 0 < μ) (hμρ : μ ≤ ρ/10^8) :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] (C : Complex V) (S T : Finset V),
      N ≤ Fintype.card V → ρ*C.order/2 ≤ S.card → (S.card : ℝ) ≤ 2*ρ*C.order →
      (T.card : ℝ) ≤ S.card/100 →
      (∀ v, (1-ρ)*C.order ≤ C.degree v) →
      (∀ v, (99/100 : ℝ)*S.card ≤ ((C.nbrs v ∩ S).card : ℝ)) →
      (∀ u v, C.graph.Adj u v → (3/4+6*ρ)*C.order ≤ ((C.link u v).card : ℝ)) →
      (∀ u v, C.graph.Adj u v → (3/4 : ℝ)*S.card ≤ ((C.link u v ∩ S).card : ℝ)) →
      (∀ v, Even ((DLP.TypedEncoding.host C).G.degree v)) →
      3 ∣ (edges (DLP.TypedEncoding.host C)).card →
      ∃ D : Finset (Finset V), IsPacking (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) D ∧
        (∀ e ∈ edges (DLP.TypedEncoding.host C) \ D.biUnion triEdges, ∀ x ∈ e, x ∈ S) ∧
        edgesMeetOutside (layerEdges S (D.biUnion triEdges)) T ∧
        ∀ v, (((layerEdges S (D.biUnion triEdges)).filter (v ∈ ·)).card : ℝ) ≤ 4*μ*C.order := by
  have hρ1 : ρ ≤ 1 := by linarith
  have hμ1 : μ ≤ 1 := by linarith only [hμρ,hρ1]
  obtain ⟨θ,η,hθ,hθ1,hη,hη1,N,hN⟩ := eventually_cover_round_numbers hρ hρ1 hμ hμρ
  obtain ⟨N',hN'⟩ := cover_round_from_density hη hη1
  refine ⟨max N N', ?_⟩
  intro V _ C S T hn hlo hhi hT hdeg hdegS hlink hlinkS heven hthree
  have hsize : (S.card : ℝ) ≤ C.order := by
    unfold Complex.order
    exact_mod_cast card_le_univ S
  obtain ⟨p⟩ := hN (Fintype.card V) ((le_max_left _ _).trans hn) S.card hlo hhi hsize
  have hnum : (199/200 : ℝ)*C.order + 3*ρ*C.order ≤ (1-ρ)*C.order := by
    have h : (199/200 : ℝ) + 3*ρ ≤ 1-ρ := by linarith only [hρsmall]
    nlinarith only [mul_le_mul_of_nonneg_right h C.order_nonneg]
  have hbudget : ((((univ : Finset V) \ S).card : ℝ) * Fintype.card V) *
      Real.exp (((μ*S.card + θ*C.order+p.d) + (μ^2*S.card+θ*C.order+2*p.d)*
        ((p.r+p.d : ℕ) : ℝ))/p.spread) < (2 : ℝ)^p.capacity := by
    have h : ((((univ : Finset V) \ S).card : ℝ)) ≤ C.order := by
      unfold Complex.order
      exact_mod_cast card_le_univ (univ \ S)
    have hpoly : (((univ : Finset V) \ S).card : ℝ) * Fintype.card V ≤ (C.order+1)^2 := by
      change (((univ : Finset V) \ S).card : ℝ) * C.order ≤ _
      nlinarith only [mul_le_mul_of_nonneg_right h C.order_nonneg,C.order_nonneg]
    exact (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le).trans_lt p.matching_budget
  have hseed := p.seed_loss_le
  change (S.card : ℝ) + max (μ*S.card+θ*C.order) (p.r : ℝ) ≤ 3*ρ*C.order at hseed
  obtain ⟨D,hD,hleft,hprotect,hcap⟩ := hN' C S T ((le_max_right _ _).trans hn)
    hT hdegS hlinkS heven hthree
    (r := p.r) (d := p.d) (q := p.centers) (K := p.spread) (L := p.capacity)
    hμ hμ1 hθ hθ1 p.error_le p.sampling_budget
    p.incidence_le p.leave_le p.spread_pos
    (fun v => by nlinarith only [hseed,hnum,hdeg v])
    (fun a v hav => by nlinarith only [hseed,hlink a v hav])
    (by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Complex.order] using p.center_budget)
    p.matching_slack hbudget
  refine ⟨D,hD,hleft,hprotect,fun v => ?_⟩
  have h : (((layerEdges S (D.biUnion triEdges)).filter (v ∈ ·)).card : ℝ) ≤ (p.r+p.d : ℕ) :=
    by exact_mod_cast hcap v
  exact h.trans p.loss_le

end DLP.Published.Lee

#print axioms DLP.Published.Lee.eventual_cover_down
