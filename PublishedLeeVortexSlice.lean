module

public import DLP.Complex
public import RequestProject.TypedTriangle.VortexJointRelativeSample

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical S07V24 TypedTriangle.RawReference

private theorem sample_pools {U J : Type*} [Fintype U] [Fintype J]
    (q η β : ℝ) (P : J → Finset U) (hq : 0 < q) (hq1 : q ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hn : 0 < Fintype.card U) (hP : ∀ j, β * Fintype.card U ≤ (P j).card)
    (hb : (Fintype.card J + 2 : ℝ) * Real.exp (-(η^2 * β^2 * q^2 / 4 * Fintype.card U)) < 1) :
    ∃ W : Finset U, (1-η)*q*Fintype.card U ≤ W.card ∧
      (W.card : ℝ) < (1+η)*q*Fintype.card U ∧
      ∀ j, ((1-η)*β/(1+η)) * W.card ≤ ((P j ∩ W).card : ℝ) := by
  let θ := η^2 * β^2 * q^2 / 4
  have hθ : θ ≤ η^2*q^2/4 := by
    have hs : β^2 ≤ 1 := by nlinarith only [hβ.le, hβ1, mul_nonneg hβ.le (sub_nonneg.mpr hβ1)]
    calc
      θ = (η^2*q^2/4)*β^2 := by dsimp [θ]; ring
      _ ≤ (η^2*q^2/4)*1 := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = η^2*q^2/4 := mul_one _
  let bad (j : J) (W : Finset U) := ((P j ∩ W).card : ℝ) < (1-η)*(β*Fintype.card U)*q
  have htail (j : J) : bprob q univ (bad j) ≤ Real.exp (-(θ*Fintype.card U)) := by
    refine (pool_tail_relative q η β (P j) hq hq1 hη hη1 hβ hn (hP j)).trans ?_
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    have hnR : 0 < (Fintype.card U : ℝ) := by exact_mod_cast hn
    have hcard : 0 < ((P j).card : ℝ) := (mul_pos hβ hnR).trans_le (hP j)
    have hupper : ((P j).card : ℝ) ≤ Fintype.card U := by exact_mod_cast card_le_univ (P j)
    calc
      θ * Fintype.card U = η^2*(β*Fintype.card U)^2*q^2/(4*Fintype.card U) := by
        dsimp [θ]
        field_simp [hnR.ne']
      _ ≤ η^2*(β*Fintype.card U)^2*q^2/(4*(P j).card) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hupper (by norm_num))
  obtain ⟨W, hlo, hhi, hgood⟩ := joint_sample_relative_size q η θ bad hq hq1 hη hη1 hn hθ htail hb
  refine ⟨W, hlo, hhi, fun j => ?_⟩
  have hnum : 0 ≤ (1-η)*β := mul_nonneg (sub_nonneg.mpr hη1) hβ.le
  have hden : 0 < 1+η := by linarith
  calc
    ((1-η)*β/(1+η)) * W.card ≤ ((1-η)*β/(1+η)) * ((1+η)*q*Fintype.card U) :=
      mul_le_mul_of_nonneg_left hhi.le (div_nonneg hnum hden.le)
    _ = (1-η)*(β*Fintype.card U)*q := by field_simp [hden.ne']
    _ ≤ ((P j ∩ W).card : ℝ) := le_of_not_gt (hgood j)

/-- A smaller sample retains every link on the previous vertex set with the
same controlled loss. The size and probability budgets are explicit. -/
theorem sample_vortex_slice {V : Type*} [Fintype V] (C : Complex V) (S : Finset V)
    (q η β : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hn : 0 < S.card)
    (hlink : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → β*S.card ≤ (((C.link u v) ∩ S).card : ℝ))
    (hb : ((S.card : ℝ)^2 + 2) * Real.exp (-(η^2*β^2*q^2/4*S.card)) < 1) :
    ∃ T ⊆ S, (1-η)*q*S.card ≤ T.card ∧ (T.card : ℝ) < (1+η)*q*S.card ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ((1-η)*β/(1+η))*T.card ≤ (((C.link u v) ∩ T).card : ℝ) := by
  let U := ↥S
  letI : DecidableEq U := Classical.decEq U
  let e : U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let P (j : U × U) : Finset U := if j.1 = j.2 then univ else
    univ.filter fun w => C.Tri j.1.val j.2.val w.val
  have hU : Fintype.card U = S.card := Fintype.card_coe S
  have hJ : Fintype.card (U × U) = S.card^2 := by rw [Fintype.card_prod, hU, pow_two]
  have hPmap (u v : U) (hne : u ≠ v) (W : Finset U) :
      (P (u,v) ∩ W).map e = (C.link u.val v.val) ∩ W.map e := by
    ext w
    simp only [mem_map, mem_inter, P, ite_eq_right hne, mem_filter,
      mem_univ, true_and, C.mem_link]
    constructor
    · rintro ⟨y, ⟨htri, hy⟩, rfl⟩
      exact ⟨htri, y, hy, rfl⟩
    · rintro ⟨htri, y, hy, rfl⟩
      exact ⟨y, ⟨htri, hy⟩, rfl⟩
  have hTall : (univ : Finset U).map e = S := by
    ext w
    simp only [mem_map, mem_univ, true_and]
    refine ⟨?_, fun hw => ⟨⟨w,hw⟩,rfl⟩⟩
    rintro ⟨y, rfl⟩
    exact y.property
  have hP (j : U × U) : β * Fintype.card U ≤ (P j).card := by
    by_cases h : j.1 = j.2
    · rw [show P j = univ by simp [P,h], card_univ]
      simpa using mul_le_mul_of_nonneg_right hβ1 (show (0 : ℝ) ≤ Fintype.card U by positivity)
    · have he := congrArg Finset.card (hPmap j.1 j.2 h univ)
      rw [inter_univ, card_map, hTall] at he
      rw [hU, he]
      exact hlink _ j.1.property _ j.2.property (Subtype.val_injective.ne h)
  obtain ⟨W, hlo, hhi, hlinks⟩ := sample_pools q η β P hq hq1 hη hη1 hβ hβ1 (by rwa [hU]) hP
    (by simpa only [hU, hJ, Nat.cast_pow] using hb)
  refine ⟨W.map e, ?_, by simpa only [card_map, hU] using hlo,
    by simpa only [card_map, hU] using hhi, ?_⟩
  · intro w hw
    obtain ⟨y, _, rfl⟩ := mem_map.mp hw
    exact y.property
  · intro u hu v hv hne
    let x : U := ⟨u,hu⟩
    let y : U := ⟨v,hv⟩
    have hxy : x ≠ y := fun h => hne (congrArg Subtype.val h)
    have hc := congrArg Finset.card (hPmap x y hxy W)
    rw [card_map] at hc
    rw [card_map, ← hc]
    exact hlinks (x,y)

end DLP.Published.Lee

#print axioms DLP.Published.Lee.sample_vortex_slice
