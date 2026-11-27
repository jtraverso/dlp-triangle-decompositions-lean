module

public import PublishedLeeVortexSlice
public import PublishedLeeVortexBudget

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical

/-- The terminal slice has bounded order. At each step the child retains links
for every distinct pair of vertices in the parent. -/
inductive VertexVortex {V : Type*} [Fintype V] (C : Complex V) (α q : ℝ) (M : ℕ) :
    Finset V → Finset V → Prop
  | stop {S : Finset V} : q * M / 2 ≤ (S.card : ℝ) → S.card ≤ M →
      VertexVortex C α q M S S
  | step {S T U : Finset V} : M < S.card → T ⊆ S →
      q * S.card / 2 ≤ (T.card : ℝ) → (T.card : ℝ) ≤ 2 * q * S.card →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → α * T.card ≤ (((C.link u v) ∩ T).card : ℝ)) →
      VertexVortex C α q M T U → VertexVortex C α q M S U

private theorem slice_factor_ge {η β : ℝ} (hη : 0 ≤ η) (hβ : β ≤ 1) :
    β - 2 * η ≤ (1 - η) * β / (1 + η) := by
  apply (le_div_iff₀ (by positivity : 0 < 1 + η)).mpr
  nlinarith only [mul_nonneg hη (sub_nonneg.mpr hβ), sq_nonneg η]

private theorem slice_budget_mono {η α β q : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (m : ℕ)
    (hb : ((m : ℝ)^2 + 2) * Real.exp (-(η^2 * α^2 * q^2 / 4 * m)) < 1) :
    ((m : ℝ)^2 + 2) * Real.exp (-(η^2 * β^2 * q^2 / 4 * m)) < 1 := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) hb
  apply neg_le_neg
  have hs : α^2 ≤ β^2 := by
    simpa only [pow_two] using mul_le_mul hαβ hαβ hα (hα.trans hαβ)
  gcongr

set_option maxHeartbeats 1200000 in
/-- For fixed positive slack and sampling fraction, Lee's one-step link
condition can be iterated down to a bounded terminal core. The cutoff may
be required to exceed the uniform order threshold of the cover-down step. -/
theorem exists_vertex_vortex_above {α δ q : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hαδ : α + δ ≤ 1)
    (hq : 0 < q) (hqsmall : q ≤ 1 / 32) (M₀ : ℕ) :
    ∃ M : ℕ, M₀ ≤ M ∧ ∀ {V : Type*} [Fintype V] (C : Complex V) (S : Finset V), M < S.card →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (α + δ) * S.card ≤ (((C.link u v) ∩ S).card : ℝ)) →
      ∃ U, VertexVortex C α q M S U := by
  let τ := vortexTolerance
  let β (m : ℕ) := α + δ - 2 * τ m
  obtain ⟨N₀, hN₀⟩ := eventually_vortexTolerance_le (show 0 < min (δ/2) (1/2) by positivity)
  obtain ⟨N₁, hN₁⟩ := eventually_vortex_budget hα hq
  let N := max 1 (max N₀ N₁)
  obtain ⟨M, hM⟩ := exists_nat_gt (max (2 * (N : ℝ) / q) (M₀ : ℝ))
  have hM₀ : M₀ ≤ M := by exact_mod_cast ((le_max_right (2 * (N : ℝ) / q) (M₀ : ℝ)).trans_lt hM).le
  have hNM : (N : ℝ) ≤ q * M / 2 := by
    have h := (div_lt_iff₀ hq).mp ((le_max_left _ _).trans_lt hM)
    nlinarith only [h]
  have hq1 : q ≤ 1 := by linarith
  have hqhalf : q/2 ≤ 1 := by linarith
  refine ⟨M, hM₀, ?_⟩
  intro V _ C
  have hbounds {S : Finset V} (hS : q*M/2 ≤ (S.card : ℝ)) : N ≤ S.card := by
    exact_mod_cast hNM.trans hS
  have hsmall {m : ℕ} (hm : N ≤ m) : τ m ≤ δ/2 ∧ τ m ≤ 1/2 := by
    have h := hN₀ m ((le_max_left N₀ N₁).trans ((le_max_right 1 (max N₀ N₁)).trans hm))
    exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩
  have hpos {m : ℕ} (hm : N ≤ m) : 0 < m := (le_max_left 1 (max N₀ N₁)).trans hm
  have chain (m : ℕ) : ∀ S : Finset V, S.card = m → q*M/2 ≤ (S.card : ℝ) →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → β m * S.card ≤ (((C.link u v) ∩ S).card : ℝ)) →
      ∃ U, VertexVortex C α q M S U := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro S hSm hS hlink
      subst m
      by_cases hstop : S.card ≤ M
      · exact ⟨S, VertexVortex.stop hS hstop⟩
      have hcontinue := Nat.lt_of_not_ge hstop
      have hn := hbounds hS
      have hη := vortexTolerance_pos (hpos hn)
      obtain ⟨hηδ, hηhalf⟩ := hsmall hn
      have hβα : α ≤ β S.card := by dsimp [β]; linarith
      have hβ1 : β S.card ≤ 1 := by dsimp [β]; linarith
      have hb := hN₁ S.card ((le_max_right N₀ N₁).trans ((le_max_right 1 (max N₀ N₁)).trans hn))
      obtain ⟨T, hTS, hlo, hhi, hlinks⟩ := sample_vortex_slice C S q (τ S.card) (β S.card) hq hq1
        hη (by linarith) (hα.trans_le hβα) hβ1 (hpos hn) hlink
        (slice_budget_mono hα.le hβα _ hb)
      have hlow : q * S.card / 2 ≤ (T.card : ℝ) := by
        calc
          q * S.card / 2 = (1/2) * q * S.card := by ring
          _ ≤ (1-τ S.card) * q * S.card := by gcongr <;> linarith
          _ ≤ _ := hlo
      have hup : (T.card : ℝ) ≤ 2 * q * S.card := by
        refine hhi.le.trans ?_
        gcongr <;> linarith
      have hT : q * M / 2 ≤ (T.card : ℝ) :=
        le_trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hcontinue.le) hq.le) (by norm_num)) hlow
      have h16R : 16 * (T.card : ℝ) ≤ S.card := by
        have h := mul_le_mul_of_nonneg_right hqsmall (show (0 : ℝ) ≤ S.card by positivity)
        linarith only [h, hup]
      have h16 : 16 * T.card ≤ S.card := by exact_mod_cast h16R
      have hpT := hpos (hbounds hT)
      have hlt : T.card < S.card := by omega
      have hgain := vortexTolerance_double hpT h16
      let f := (1 - τ S.card) * β S.card / (1 + τ S.card)
      have hfactor : β T.card ≤ f := by
        have hh := slice_factor_ge hη.le hβ1
        change β T.card ≤ (1 - τ S.card) * β S.card / (1 + τ S.card)
        refine le_trans ?_ hh
        dsimp [β]
        linarith only [hgain]
      have hβT : α ≤ β T.card := by
        have hh := (hsmall (hbounds hT)).1
        dsimp [β]
        linarith only [hh]
      have hnext : ∀ u ∈ T, ∀ v ∈ T, u ≠ v →
          β T.card * T.card ≤ (((C.link u v) ∩ T).card : ℝ) := by
        intro u hu v hv hne
        exact (mul_le_mul_of_nonneg_right hfactor (by positivity)).trans
          (hlinks u (hTS hu) v (hTS hv) hne)
      obtain ⟨U, hU⟩ := ih T.card hlt T rfl hT hnext
      refine ⟨U, VertexVortex.step hcontinue hTS hlow hup ?_ hU⟩
      intro u hu v hv hne
      exact (mul_le_mul_of_nonneg_right (hβT.trans hfactor) (by positivity)).trans (hlinks u hu v hv hne)
  intro S hS hlinks
  refine chain S.card S rfl ?_ ?_
  · have hm : (M : ℝ) ≤ S.card := by exact_mod_cast hS.le
    have h := mul_le_mul_of_nonneg_right hqhalf (show (0 : ℝ) ≤ M by positivity)
    nlinarith only [h, hm]
  · intro u hu v hv hne
    have hβ : β S.card ≤ α + δ := by
      have hτ : 0 ≤ τ S.card := by dsimp [τ, vortexTolerance]; positivity
      dsimp [β]
      linarith only [hτ]
    exact (mul_le_mul_of_nonneg_right hβ (by positivity)).trans (hlinks u hu v hv hne)

theorem exists_vertex_vortex {α δ q : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hαδ : α + δ ≤ 1)
    (hq : 0 < q) (hqsmall : q ≤ 1 / 32) :
    ∃ M : ℕ, ∀ {V : Type*} [Fintype V] (C : Complex V) (S : Finset V), M < S.card →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (α + δ) * S.card ≤ (((C.link u v) ∩ S).card : ℝ)) →
      ∃ U, VertexVortex C α q M S U := by
  obtain ⟨M,_,hM⟩ := exists_vertex_vortex_above hα hδ hαδ hq hqsmall 0
  exact ⟨M,hM⟩

/-- The terminal slice is contained in each preceding slice, and its order
is bounded by the chosen cutoff. -/
theorem VertexVortex.terminal_bounds {V : Type*} [Fintype V] {C : Complex V}
    {α q : ℝ} {M : ℕ} {S U : Finset V} (h : VertexVortex C α q M S U) :
    U ⊆ S ∧ q*M/2 ≤ (U.card : ℝ) ∧ U.card ≤ M := by
  induction h with
  | stop hl hu => exact ⟨Subset.rfl,hl,hu⟩
  | step _ hsub _ _ _ _ ih => exact ⟨ih.1.trans hsub,ih.2⟩

end DLP.Published.Lee

#print axioms DLP.Published.Lee.exists_vertex_vortex
#print axioms DLP.Published.Lee.exists_vertex_vortex_above
#print axioms DLP.Published.Lee.VertexVortex.terminal_bounds
