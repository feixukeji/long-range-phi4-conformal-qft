import ConformalPhi4.Volume.MarkProduct

/-! The charge of a marked B9/B11 corner uses the same numerical
step, with a loss of twelve per occupied fine block. -/
open MeasureTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS JetN Cluster Polymer ActBound Extraction Reblock Classical

local instance (priority := high) mstepEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable {a L : ℕ} [NeZero a] [NeZero L] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m t : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {x y : Site (a*P.L)} {r : Sm → ℝ} {k : Pol (a*P.L) ℝ}
  {K : Sm → Activities (a*P.L)} {γ : Measure Sm}

lemma marked_cost {ι μ : Type} [Fintype ι] (q : ι → μ) (C : Finset (Finset ι ⊕ ι))
    (hc : C ⊆ (polys univ).disjSum univ) (he : C.Nonempty)
    {k : Finset ι → ℝ} (hn : ∀ Y, 0 ≤ k Y) {p T : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ T) :
    ((∏ Y ∈ C.toLeft, k Y) * p^C.toRight.card * T * (3*2^(occ C).card)) *
      2^(supp (cl q) C).card ≤
    T * ∏ t ∈ C, Sum.elim (fun Y => 12 ^ Y.card * k Y) (fun _ => 12 * p) t := by
  let n := (∑ Y ∈ C.toLeft, Y.card) + C.toRight.card
  have ho : (occ C).card ≤ n :=
    (card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _)
  have h₁ : 1 ≤ n := by
    obtain ⟨a,ha⟩ := he
    rcases a with Y|i
    · have hh := (mem_polys.mp (inl_mem_disjSum.mp (hc ha))).2
      exact (card_pos.mpr hh).trans_le ((single_le_sum (f := Finset.card)
        (fun _ _ => Nat.zero_le _) (mem_toLeft.mpr ha)).trans (Nat.le_add_right _ _))
    exact (card_pos.mpr ⟨_,mem_toRight.mpr ha⟩).trans_le (Nat.le_add_left _ _)
  have h₂ : 3 * (2:ℝ)^(occ C).card * 2^(supp (cl q) C).card ≤ 12^n := by
    rw [show (12:ℝ) = 3*2*2 by norm_num,mul_pow,mul_pow]
    exact mul_le_mul (mul_le_mul (le_self_pow₀ (by norm_num) (by omega : n ≠ 0))
      (pow_le_pow_right₀ one_le_two ho) (by positivity) (by positivity))
      (pow_le_pow_right₀ one_le_two (cl_card q C)) (by positivity) (by positivity)
  rw [Step.prod_sum_elim,prod_mul_distrib,prod_pow_eq_pow_sum,prod_const,mul_pow,mul_assoc
    ((∏ Y ∈ C.toLeft, k Y) * p^C.toRight.card * T)]
  refine (mul_le_mul_of_nonneg_left h₂ (mul_nonneg (mul_nonneg
    (prod_nonneg fun Y _ => hn Y) (pow_nonneg hp _)) ht)).trans_eq ?_
  unfold n
  rw [pow_add]; ring

variable (ha : 29 ≤ a) (h : A.Critical g m) (he : P.A*ε ≤ 1) (n : ℕ)
    (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (H : Strong A (81*P.κ) (81*P.κ')) (ht : 1 ≤ t) (hr : CubeBound γ r)
    (hk : Charge a A x y t r K k)
include ha h he law H ht hr hk

theorem Charge.integrated (X : Finset (Site a)) :
    JetBd A.S.rg.h P.κ X (fun φ => (actual a A g m n φ).integrated γ (K φ) X)
      (parentCost a P.L x y t X * fluctCost a P.L 12 (pCost A) k X) := by
  unfold Slice.integrated 𝒮 fluctCost nact Extraction.act
  rw [mul_sum]
  apply JetBd.sum
  intro C hC
  obtain ⟨⟨hs,hc⟩,hz⟩ := by simpa only [mem_filter,mem_powerset] using hC
  by_cases ho : Ok Adj C
  swap
  · simp only [wgt,if_neg ho,mul_zero]
    exact JetBd.zero _ _ _
  rw [if_pos ho]
  subst X
  let Z := supp (cl (parent a P.L)) C
  have hu : occ C ⊆ children P.L Z := fun _ hx => mem_child_chart.mpr (mem_supp_cl hx)
  let G := integrand A g m n K C.toLeft C.toRight
  have hm (ψ) : Measurable (G ψ) := by
    change Measurable (fun ζ => integrand A g m n K C.toLeft C.toRight ψ ζ)
    simp only [integrand,Pi.mul_apply,Finset.prod_apply]
    exact (Finset.measurable_prod _ fun Y _ => hk.2.1 ψ Y).mul
      (Finset.measurable_prod _ fun _ _ => local_meas (actual_local n A g m ψ _))
  have ht' : 0 ≤ parentCost a P.L x y t Z := zero_le_one.trans (twoCost_one ht _ _ _)
  have hn := (pCost_pos A).le
  have hq := marked_average (by omega) law H hu hr G hm
    (mul_nonneg (mul_nonneg (prod_nonneg (fun Y _ => hk.1 Y)) (pow_nonneg hn _)) ht')
    (fun _ hp _ hf _ hz => hk.product h n ht ho hu hp hf hz (hr.lower _))
  refine JetBd.mono ?_ (marked_cost (parent a P.L) C hs hc.1 hk.1 hn ht')
  intro φ hp f hf
  let I := units (parent a P.L) univ Z \ occ C
  have hi : ∀ x ∈ I, parent a P.L x ∈ Z := fun _ hx => (mem_filter.mp (mem_sdiff.mp hx).1).2
  obtain ⟨h₁,h₂⟩ := hq φ hp f hf
  obtain ⟨h₃,h₄⟩ := uncovered_jet h he n hp hf I hi
  simp only [wgt,if_pos ho]
  refine ⟨h₁.mul h₃,(Jn_mul_le h₁ h₃ 0).trans ?_⟩
  refine (mul_le_mul h₂ h₄ (Jn_nonneg ..) ((Jn_nonneg ..).trans h₂)).trans_eq ?_
  exact mul_right_comm _ _ _

theorem Charge.output (hR : 1 < diskRadius A) (X : Finset (Site a)) :
    JetBd A.S.rg.h P.κ X (fun φ => (actual a A g m n φ).output γ (K φ) X)
      (parentCost a P.L x y t X * stepCost a P.L 12 (pCost A) (diskRate (diskRadius A)) k X) := by
  have hn (Y) : 0 ≤ fluctCost a P.L 12 (pCost A) k Y := by
    refine nact_nonneg ?_ Y
    rintro (W|i)
    · exact mul_nonneg (by positivity) (hk.1 W)
    exact mul_nonneg (by norm_num) (pCost_pos A).le
  have hr' : 0 ≤ diskRate (diskRadius A) := by
    have : 0 < diskRadius A := by linarith
    unfold diskRate; positivity
  refine (actual_extract_jet ha h n hR γ K (fun Y => mul_nonneg
    (zero_le_one.trans (twoCost_one ht _ _ _)) (hn Y))
    (hk.integrated ha h he n law H ht hr) X).mono ?_
  exact exCost_anchor ht hr' _ _ hn X

end
end ConformalPhi4.Volume
