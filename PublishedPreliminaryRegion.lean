module

public import PublishedThreshold

@[expose] public section

/-! The preliminary density region in DLP §1.3, obtained from Theorem 1.4. -/

namespace DLP.Published

noncomputable def preliminaryCubic (x : ℝ) : ℝ := 8*x^3-22*x^2+10*x-1

theorem preliminaryCubic_root :
    ∃! x : ℝ, x ∈ Set.Icc 0 (1/6 : ℝ) ∧ preliminaryCubic x = 0 := by
  have hcont : Continuous preliminaryCubic := by
    unfold preliminaryCubic
    fun_prop
  have hmono : StrictMonoOn preliminaryCubic (Set.Icc 0 (1/6 : ℝ)) := by
    intro x hx y hy hxy
    have hp : 0 < 10-22*(y+x)+8*(y^2+y*x+x^2) := by
      nlinarith [hx.2, hy.2, sq_nonneg x, sq_nonneg y, mul_nonneg hy.1 hx.1]
    have hh := mul_pos (sub_pos.mpr hxy) hp
    unfold preliminaryCubic
    nlinarith only [hh]
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1/6)
    hcont.continuousOn (show (0 : ℝ) ∈
      Set.Icc (preliminaryCubic 0) (preliminaryCubic (1/6)) by norm_num [preliminaryCubic, Set.mem_Icc])
  exact ⟨x, ⟨hx, he⟩, fun y hy => hmono.injOn hy.1 hx (hy.2.trans he.symm)⟩

theorem inDomain_preliminary_region {x d₁ d₂ : ℝ}
    (hx : x ∈ Set.Icc 0 (1/6 : ℝ))
    (h₁ : d₁ ∈ Set.Ioc 0 1) (h₂ : d₂ ∈ Set.Icc 0 1)
    (h : 2*d₁+d₂ ≤ x) : InDomain d₁ d₂ := by
  apply theorem_1_4_domain h₁ h₂
  have hp := h₁.1
  have hu := hx.2
  linarith

end DLP.Published

#print axioms DLP.Published.preliminaryCubic_root
#print axioms DLP.Published.inDomain_preliminary_region

