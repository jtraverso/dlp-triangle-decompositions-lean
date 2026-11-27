module

public import PublishedLeeReserveSampling

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical S07V24

variable {I V : Type*} [Fintype I] [Fintype V]

private def rowBit (i : I) : V ↪ Finset (I × V) where
  toFun v := {(i,v)}
  inj' := by intro v w h; simpa using h

private def colBit (v : V) : I ↪ Finset (I × V) where
  toFun i := {(i,v)}
  inj' := by intro i j h; simpa using h

private def twoBits (i j : I) : V ↪ Finset (I × V) where
  toFun v := {(i,v),(j,v)}
  inj' := by
    intro v w h
    change ({(i,v),(j,v)} : Finset (I × V)) = {(i,w),(j,w)} at h
    have hh : (i,v) ∈ ({(i,w),(j,w)} : Finset (I × V)) := by
      rw [← h]
      exact mem_insert_self _ _
    rcases mem_insert.mp hh with h | h
    · exact congrArg Prod.snd h
    · exact congrArg Prod.snd (mem_singleton.mp h)

private theorem rowBit_apply (i : I) (v : V) : rowBit i v = {(i,v)} := rfl
private theorem colBit_apply (v : V) (i : I) : colBit v i = {(i,v)} := rfl
private theorem twoBits_apply (i j : I) (v : V) : twoBits i j v = {(i,v),(j,v)} := rfl

private theorem count_map {Z : Type*} (e : Z ↪ Finset (I × V)) (S : Finset Z) (W : Finset (I × V)) :
    countPattern (S.map e) W = ((S.filter fun z => e z ⊆ W).card : ℝ) := by
  simp only [countPattern, ccount, id_eq, filter_map, card_map, Function.comp_def]

private theorem disjoint_bit_image {Z : Type*} (e : Z ↪ Finset (I × V)) (S : Finset Z)
    (h : ∀ x y, x ≠ y → Disjoint (e x) (e y)) : (↑(S.map e) : Set (Finset (I × V))).PairwiseDisjoint id := by
  intro a ha b hb hn
  obtain ⟨x,_,rfl⟩ := mem_map.mp ha
  obtain ⟨y,_,rfl⟩ := mem_map.mp hb
  exact h x y (fun hxy => hn (congrArg e hxy))

/-- Simultaneous sampling of crossing pools. Row tests count a single pool in
an arbitrary target set, pair tests count intersections in an arbitrary target,
and column tests control the number of pools containing each vertex. -/
theorem sample_crossing_pools (q θ : ℝ) {N : ℕ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hI : Fintype.card I ≤ N) (hV : Fintype.card V ≤ N)
    (B : I → Finset V) (rows : Finset (I × Finset V)) (pairs : Finset (I × I × Finset V))
    (cols : Finset V) (hne : ∀ x ∈ pairs, x.1 ≠ x.2.1)
    (hbudget : 2 * (rows.card + pairs.card + cols.card : ℝ) * Real.exp (-(θ^2*N/8)) < 1) :
    ∃ A : I → Finset V, (∀ i, A i ⊆ B i) ∧
      (∀ x ∈ rows, |((A x.1 ∩ x.2).card : ℝ) - q*(B x.1 ∩ x.2).card| ≤ θ*N) ∧
      (∀ x ∈ pairs, |((A x.1 ∩ A x.2.1 ∩ x.2.2).card : ℝ) -
        q^2*(B x.1 ∩ B x.2.1 ∩ x.2.2).card| ≤ θ*N) ∧
      ∀ v ∈ cols, |(((univ.filter fun i => v ∈ A i).card : ℝ)) -
        q*(univ.filter fun i => v ∈ B i).card| ≤ θ*N := by
  let test := (rows.disjSum pairs).disjSum cols
  let F : ((I × Finset V) ⊕ (I × I × Finset V)) ⊕ V → Finset (Finset (I × V))
    | .inl (.inl (i,T)) => (B i ∩ T).map (rowBit i)
    | .inl (.inr (i,j,T)) => (B i ∩ B j ∩ T).map (twoBits i j)
    | .inr v => (univ.filter fun i => v ∈ B i).map (colBit v)
  have hsmall : ∀ j ∈ test, (F j).card ≤ N := by
    rintro ((⟨i,T⟩ | ⟨i,j,T⟩) | v) _
    · simpa only [F,card_map] using (card_le_univ (B i ∩ T)).trans hV
    · simpa only [F,card_map] using (card_le_univ (B i ∩ B j ∩ T)).trans hV
    · simpa only [F,card_map] using (card_le_univ (univ.filter fun i => v ∈ B i)).trans hI
  have hbits : ∀ j ∈ test, ∀ e ∈ F j, e.card ≤ 2 := by
    rintro ((⟨i,T⟩ | ⟨i,j,T⟩) | v) _ e he <;>
      obtain ⟨z,_,rfl⟩ := mem_map.mp he
    · simp [rowBit_apply]
    · simpa only [twoBits_apply, card_singleton] using (card_insert_le (i,z) ({(j,z)} : Finset (I × V)))
    · simp [colBit_apply]
  have hdis : ∀ j ∈ test, (F j : Set (Finset (I × V))).PairwiseDisjoint id := by
    rintro ((⟨i,T⟩ | ⟨i,j,T⟩) | v) _ <;> refine disjoint_bit_image _ _ fun a b hab => ?_
    · apply disjoint_left.mpr
      intro x ha hb
      rw [rowBit_apply] at ha hb
      exact hab (congrArg Prod.snd ((mem_singleton.mp ha).symm.trans (mem_singleton.mp hb)))
    · have hs (w : V) (x : I × V) (hx : x ∈ twoBits i j w) : x.2 = w := by
        change x ∈ ({(i,w),(j,w)} : Finset (I × V)) at hx
        rcases mem_insert.mp hx with h | h
        · exact congrArg Prod.snd h
        · exact congrArg Prod.snd (mem_singleton.mp h)
      exact disjoint_left.mpr fun x ha hb => hab ((hs _ _ ha).symm.trans (hs _ _ hb))
    · apply disjoint_left.mpr
      intro x ha hb
      rw [colBit_apply] at ha hb
      exact hab (congrArg Prod.fst ((mem_singleton.mp ha).symm.trans (mem_singleton.mp hb)))
  obtain ⟨W,hW⟩ := sample_reserve_patterns q θ hq hq1 hθ hθ1 test F hsmall hbits hdis
    (by simpa [test, Nat.cast_add] using hbudget)
  let A (i : I) := (B i).filter fun v => (i,v) ∈ W
  refine ⟨A,fun _ => filter_subset _ _, ?_, ?_, ?_⟩
  · rintro ⟨i,T⟩ hi
    have h := hW (.inl (.inl (i,T))) (inl_mem_disjSum.mpr (inl_mem_disjSum.mpr hi))
    have hc : ((B i ∩ T).filter fun v => rowBit i v ⊆ W) = A i ∩ T := by
      ext v
      simp only [A,rowBit_apply,mem_filter,mem_inter,singleton_subset_iff]
      tauto
    rw [show F (.inl (.inl (i,T))) = (B i ∩ T).map (rowBit i) from rfl,
      count_map, hc] at h
    simpa only [rowBit_apply,sum_map,card_singleton,pow_one,sum_const,nsmul_eq_mul,mul_comm] using h
  · rintro ⟨i,j,T⟩ hij
    have hij' := hne (i,j,T) hij
    have h := hW (.inl (.inr (i,j,T))) (inl_mem_disjSum.mpr (inr_mem_disjSum.mpr hij))
    have hc : ((B i ∩ B j ∩ T).filter fun v => twoBits i j v ⊆ W) = A i ∩ A j ∩ T := by
      ext v
      simp only [A,twoBits_apply,mem_filter,mem_inter,insert_subset_iff,
        singleton_subset_iff]
      tauto
    have hb (v : V) : (twoBits i j v).card = 2 := by
      rw [show twoBits i j v = ({(i,v),(j,v)} : Finset (I × V)) from rfl,card_pair]
      exact fun h => hij' (congrArg Prod.fst h)
    simpa only [F,count_map,hc,sum_map,hb,sum_const,nsmul_eq_mul,mul_comm] using h
  · intro v hv
    have h := hW (.inr v) (inr_mem_disjSum.mpr hv)
    have hc : ((univ.filter fun i => v ∈ B i).filter fun i => colBit v i ⊆ W) =
        (univ.filter fun i => v ∈ A i) := by
      ext i
      simp [A,colBit_apply]
    rw [show F (.inr v) = (univ.filter fun i => v ∈ B i).map (colBit v) from rfl,
      count_map, hc] at h
    simpa only [colBit_apply,sum_map,card_singleton,pow_one,sum_const,nsmul_eq_mul,mul_comm] using h

end DLP.Published.Lee

#print axioms DLP.Published.Lee.sample_crossing_pools
