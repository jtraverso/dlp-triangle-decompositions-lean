module

public import Mathlib

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical

variable {I J E : Type*} [DecidableEq E]

private def matchingPotential (tests : Finset J) (Q : J → Finset E)
    (p : I → J → ℝ) (todo : Finset I) (used : Finset E) : ℝ :=
  ∑ j ∈ tests, (2 : ℝ) ^ (used ∩ Q j).card * ∏ i ∈ todo, (1 + p i j)

private theorem extend_small_potential (tests : Finset J) (Q : J → Finset E)
    (p : I → J → ℝ) (todo : Finset I) (i : I) (hi : i ∉ todo) (used : Finset E)
    {K : ℕ} (hK : 0 < K) (B : Fin K → Finset E) (hdis : ∀ k, Disjoint used (B k))
    (hp : ∀ i j, 0 ≤ p i j)
    (hone : ∀ j ∈ tests, ∀ k, (B k ∩ Q j).card ≤ 1)
    (havg : ∀ j ∈ tests, (∑ k, ((B k ∩ Q j).card : ℝ)) ≤ K * p i j) :
    ∃ k, matchingPotential tests Q p todo (used ∪ B k) ≤
      matchingPotential tests Q p (insert i todo) used := by
  have hrow (j : J) (hj : j ∈ tests) :
      (∑ k, (2 : ℝ) ^ ((used ∪ B k) ∩ Q j).card * ∏ a ∈ todo, (1+p a j)) ≤
        K * ((2 : ℝ) ^ (used ∩ Q j).card * ∏ a ∈ insert i todo, (1+p a j)) := by
    let w := (2 : ℝ) ^ (used ∩ Q j).card * ∏ a ∈ todo, (1 + p a j)
    have hw : 0 ≤ w := mul_nonneg (by positivity) (prod_nonneg fun a _ => by linarith [hp a j])
    have hterm (k : Fin K) :
        (2 : ℝ) ^ ((used ∪ B k) ∩ Q j).card * ∏ a ∈ todo, (1+p a j) =
          w * (1 + ((B k ∩ Q j).card : ℝ)) := by
      have hd : Disjoint (used ∩ Q j) (B k ∩ Q j) :=
        (hdis k).mono inter_subset_left inter_subset_left
      rw [union_inter_distrib_right, card_union_of_disjoint hd, pow_add]
      have hc := hone j hj k
      have he : (2 : ℝ) ^ (B k ∩ Q j).card = 1 + ((B k ∩ Q j).card : ℝ) := by
        rcases (show (B k ∩ Q j).card = 0 ∨ (B k ∩ Q j).card = 1 by omega) with h | h <;>
          norm_num [h]
      rw [he]
      dsimp [w]
      ring
    simp only [hterm, ← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, prod_insert hi]
    calc
      w * ((K : ℝ) + ∑ k, ((B k ∩ Q j).card : ℝ)) ≤ w * ((K : ℝ) + K * p i j) :=
        mul_le_mul_of_nonneg_left (add_le_add_right (havg j hj) _) hw
      _ = _ := by dsimp [w]; ring
  have hs : (∑ k, matchingPotential tests Q p todo (used ∪ B k)) ≤
      K * matchingPotential tests Q p (insert i todo) used := by
    unfold matchingPotential
    rw [sum_comm, mul_sum]
    exact sum_le_sum hrow
  by_contra! hn
  have hne : (univ : Finset (Fin K)).Nonempty := ⟨⟨0,hK⟩,mem_univ _⟩
  have hh := sum_lt_sum_of_nonempty hne (fun k _ => hn k)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  exact (not_lt_of_ge hs) hh

private theorem potential_controls_load (tests : Finset J) (Q : J → Finset E)
    (p : I → J → ℝ) (hp : ∀ i j, 0 ≤ p i j) (todo : Finset I) (used : Finset E) {L : ℕ}
    (hsmall : matchingPotential tests Q p todo used < (2 : ℝ)^L) :
    ∀ j ∈ tests, (used ∩ Q j).card < L := by
  intro j hj
  have ha : ∀ k, 0 ≤ ∏ i ∈ todo, (1 + p i k) :=
    fun k => prod_nonneg fun i _ => by linarith [hp i k]
  have hb : 1 ≤ ∏ i ∈ todo, (1 + p i j) :=
    one_le_prod₀ fun i _ => by linarith [hp i j]
  have hbase : 0 ≤ (2 : ℝ)^(used ∩ Q j).card := by positivity
  have hterms (k : J) (_ : k ∈ tests) :
      0 ≤ (2 : ℝ)^(used ∩ Q k).card * ∏ i ∈ todo, (1 + p i k) :=
    mul_nonneg (by positivity) (ha k)
  have hle : (2 : ℝ)^(used ∩ Q j).card ≤ matchingPotential tests Q p todo used :=
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb hbase :
      (2 : ℝ)^(used ∩ Q j).card ≤ (2 : ℝ)^(used ∩ Q j).card * ∏ i ∈ todo, (1 + p i j)).trans
      (single_le_sum hterms hj)
  by_contra! h
  exact (not_lt_of_ge (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h)) (hle.trans_lt hsmall)

/-- Select one set at every step, all pairwise disjoint. The available options
can depend on the sets already selected. Each monitor gains at most one element
per option, and the sum of gains over the options admits a uniform budget. -/
theorem disjoint_choices_of_monitor_budget (steps : Finset I) (tests : Finset J)
    (Q : J → Finset E) (p : I → J → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (Good : I → Finset E → Prop) {K L : ℕ} (hK : 0 < K)
    (hinit : (∑ j ∈ tests, ∏ i ∈ steps, (1+p i j)) < (2 : ℝ)^L)
    (hchoice : ∀ i ∈ steps, ∀ used : Finset E, (∀ j ∈ tests, (used ∩ Q j).card < L) →
      ∃ B : Fin K → Finset E, (∀ k, Good i (B k) ∧ Disjoint used (B k)) ∧
        (∀ j ∈ tests, ∀ k, (B k ∩ Q j).card ≤ 1) ∧
        ∀ j ∈ tests, (∑ k, ((B k ∩ Q j).card : ℝ)) ≤ K * p i j) :
    ∃ F : I → Finset E, (∀ i ∈ steps, Good i (F i)) ∧ (steps : Set I).PairwiseDisjoint F := by
  have go : ∀ todo ⊆ steps, ∀ used : Finset E,
      matchingPotential tests Q p todo used < (2 : ℝ)^L →
      ∃ F : I → Finset E, (∀ i ∈ todo, Good i (F i) ∧ Disjoint used (F i)) ∧
        (todo : Set I).PairwiseDisjoint F := by
    intro todo
    induction todo using Finset.induction_on with
    | empty =>
      intro _ _ _
      exact ⟨fun _ => ∅, by simp, by simp⟩
    | @insert i todo hi ih =>
      intro hsub used hsmall
      obtain ⟨B, hB, hone, havg⟩ := hchoice i (hsub (mem_insert_self _ _)) used
        (potential_controls_load tests Q p hp _ used hsmall)
      obtain ⟨k,hk⟩ := extend_small_potential tests Q p todo i hi used hK B
        (fun k => (hB k).2) hp hone havg
      obtain ⟨F, hF, hpair⟩ := ih (subset_insert _ _ |>.trans hsub) (used ∪ B k) (hk.trans_lt hsmall)
      refine ⟨Function.update F i (B k), ?_, ?_⟩
      · intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · simpa using hB k
        · have hne : a ≠ i := fun h => hi (h ▸ ha)
          rw [Function.update_of_ne hne]
          exact ⟨(hF a ha).1, ((hF a ha).2).mono subset_union_left Subset.rfl⟩
      · intro a ha b hb hne
        change a ∈ insert i todo at ha
        change b ∈ insert i todo at hb
        change Disjoint (Function.update F i (B k) a) (Function.update F i (B k) b)
        by_cases hai : a = i
        · subst a
          have hbt := (mem_insert.mp hb).resolve_left hne.symm
          rw [Function.update_self, Function.update_of_ne hne.symm]
          exact ((hF b hbt).2).mono subset_union_right Subset.rfl
        · have hat := (mem_insert.mp ha).resolve_left hai
          by_cases hbi : b = i
          · subst b
            rw [Function.update_of_ne hai, Function.update_self]
            exact (((hF a hat).2).mono subset_union_right Subset.rfl).symm
          · rw [Function.update_of_ne hai, Function.update_of_ne hbi]
            exact hpair hat ((mem_insert.mp hb).resolve_left hbi) hne
  obtain ⟨F,hF,hpair⟩ := go steps (Subset.rfl) ∅ (by simpa [matchingPotential] using hinit)
  exact ⟨F, fun i hi => (hF i hi).1, hpair⟩

end DLP.Published.Lee

#print axioms DLP.Published.Lee.disjoint_choices_of_monitor_budget
