module

public import PublishedLeeCrossingPools
public import DLP.Complex

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical

variable {V : Type} [Fintype V]

/-- Select the crossing reserves for one cover-down step. The two sets of
lower bounds before sampling measure the available single and common links. -/
theorem cover_pools (C : Complex V) (S : Finset V) (B : V → Finset V)
    {μ θ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (herror : θ*C.order ≤ μ^2*S.card/100)
    (hbudget : 8*(C.order+1)^2*Real.exp (-(θ^2*C.order/8)) < 1)
    (hsize : ∀ i ∉ S, (9/10 : ℝ)*S.card ≤ (B i).card)
    (hrow : ∀ i ∉ S, ∀ x ∈ S, C.graph.Adj i x →
      (7/10 : ℝ)*S.card ≤ ((B i ∩ C.link i x).card : ℝ))
    (hpair : ∀ i ∉ S, ∀ j ∉ S, C.graph.Adj i j →
      (7/10 : ℝ)*S.card ≤ ((B i ∩ B j ∩ C.link i j).card : ℝ)) :
    ∃ A : V → Finset V, (∀ i, A i ⊆ B i) ∧
      (∀ i ∉ S, (4/5 : ℝ)*μ*S.card ≤ (A i).card) ∧
      (∀ i, ((A i).card : ℝ) ≤ μ*(B i).card + θ*C.order) ∧
      (∀ i ∉ S, ∀ x ∈ S, C.graph.Adj i x →
        (69/100 : ℝ)*μ*S.card ≤ ((A i ∩ C.link i x).card : ℝ)) ∧
      (∀ i j, i ≠ j → ((A i ∩ A j).card : ℝ) ≤ μ^2*(B i ∩ B j).card + θ*C.order) ∧
      (∀ i ∉ S, ∀ j ∉ S, C.graph.Adj i j →
        (69/100 : ℝ)*μ^2*S.card ≤ ((A i ∩ A j ∩ C.link i j).card : ℝ)) ∧
      ∀ v, (((univ : Finset V).filter fun i => v ∈ A i).card : ℝ) ≤ (μ+θ)*C.order := by
  let n := Fintype.card V
  have hnC : (n : ℝ) = C.order := rfl
  let row (i : V) : Finset (V × Finset V) := insert (i,univ) (S.image fun x => (i,C.link i x))
  let rows := (univ : Finset V).biUnion row
  let ind := (univ : Finset (V × V)).filter fun x => x.1 ≠ x.2
  let pair (x : V × V) : Finset (V × V × Finset V) :=
    {(x.1,x.2,univ),(x.1,x.2,C.link x.1 x.2)}
  let pairs := ind.biUnion pair
  have hrows : rows.card ≤ n*(n+1) := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _i : V, (n+1) := sum_le_sum fun i _ =>
        (card_insert_le _ _).trans (Nat.add_le_add_right
          (card_image_le.trans (card_le_univ S)) 1)
      _ = _ := by simp [n]
  have hpairs : pairs.card ≤ 2*n^2 := by
    have hi : ind.card ≤ n^2 := by
      exact (card_filter_le _ _).trans (by simp [n,Fintype.card_prod,pow_two])
    calc
      _ ≤ ∑ _ ∈ ind, 2 := card_biUnion_le.trans (sum_le_sum fun x _ => by
        simpa only [pair,card_singleton] using
          card_insert_le (x.1,x.2,(univ : Finset V)) { (x.1,x.2,C.link x.1 x.2) })
      _ = 2*ind.card := by simp [mul_comm]
      _ ≤ 2*n^2 := Nat.mul_le_mul_left 2 hi
  have hcount : 2*(rows.card+pairs.card+n) ≤ 8*(n+1)^2 := by nlinarith
  have hcountR : 2*((rows.card : ℝ)+pairs.card+n) ≤ 8*((n : ℝ)+1)^2 := by exact_mod_cast hcount
  have hbudget' : 2*((rows.card : ℝ)+pairs.card+(univ : Finset V).card)*Real.exp (-(θ^2*n/8)) < 1 := by
    rw [card_univ]
    exact (mul_le_mul_of_nonneg_right hcountR (Real.exp_pos _).le).trans_lt hbudget
  have hne : ∀ x ∈ pairs, x.1 ≠ x.2.1 := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    have hh := (mem_filter.mp hi).2
    rcases mem_insert.mp hx with rfl | h
    · exact hh
    · obtain rfl := mem_singleton.mp h
      exact hh
  obtain ⟨A,hA,hR,hP,hC⟩ := sample_crossing_pools μ θ hμ.le hμ1 hθ hθ1
    (le_refl n) (le_refl n) B rows pairs (univ : Finset V) hne hbudget'
  rw [hnC] at hR hP hC
  have hsizeA (i : V) : |((A i).card : ℝ)-μ*(B i).card| ≤ θ*C.order := by
    have hi : (i,univ) ∈ rows := mem_biUnion.mpr ⟨i,mem_univ _,mem_insert_self _ _⟩
    simpa only [inter_univ] using hR (i,univ) hi
  have hμerr : θ*C.order ≤ μ*S.card/100 := by
    have h := mul_le_mul_of_nonneg_left hμ1 hμ.le
    have hm := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ S.card by positivity)
    have htarget : μ^2*S.card/100 ≤ μ*S.card/100 := by rw [pow_two]; linarith only [hm]
    exact herror.trans htarget
  refine ⟨A,hA,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · intro i hi
    have h := (abs_le.mp (hsizeA i)).1
    have hs := mul_le_mul_of_nonneg_left (hsize i hi) hμ.le
    nlinarith only [h,hμerr,hs,show 0 ≤ μ*(S.card : ℝ) by positivity]
  · intro i
    linarith only [(abs_le.mp (hsizeA i)).2]
  · intro i hi x hx hadj
    have ht : (i,C.link i x) ∈ rows := mem_biUnion.mpr
      ⟨i,mem_univ _,mem_insert_of_mem (mem_image.mpr ⟨x,hx,rfl⟩)⟩
    have h := (abs_le.mp (hR (i,C.link i x) ht)).1
    have hd := mul_le_mul_of_nonneg_left (hrow i hi x hx hadj) hμ.le
    dsimp only at h
    nlinarith only [h,hd,hμerr]
  · intro i j hij
    have ht : (i,j,univ) ∈ pairs := mem_biUnion.mpr
      ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩,mem_insert_self _ _⟩
    have h := (abs_le.mp (hP (i,j,univ) ht)).2
    simp only [inter_univ] at h
    linarith
  · intro i hi j hj hij
    have ht : (i,j,C.link i j) ∈ pairs := mem_biUnion.mpr
      ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij.ne⟩,mem_insert_of_mem (mem_singleton_self _)⟩
    have h := (abs_le.mp (hP (i,j,C.link i j) ht)).1
    have hd := mul_le_mul_of_nonneg_left (hpair i hi j hj hij) (sq_nonneg μ)
    dsimp only at h
    nlinarith only [h,hd,herror]
  · intro v
    have h := (abs_le.mp (hC v (mem_univ _))).2
    have hn : ((univ.filter fun i => v ∈ B i).card : ℝ) ≤ C.order := by
      unfold Complex.order
      exact_mod_cast card_le_univ (univ.filter fun i => v ∈ B i)
    linarith only [h,mul_le_mul_of_nonneg_left hn hμ.le]

end DLP.Published.Lee

#print axioms DLP.Published.Lee.cover_pools
