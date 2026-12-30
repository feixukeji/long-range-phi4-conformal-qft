import ConformalPhi4.Volume.JetProduct
import ConformalPhi4.Volume.ActualDisk

/-! A full torus jet step with a numerical majorant. The loss per fine
block is deliberately coarse. The parameter in the root weight can be
taken arbitrarily large before the coupling interval is chosen. -/
open MeasureTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS JetN Cluster Polymer ActBound Extraction Reblock Classical

attribute [local irreducible] Dg
local instance (priority := high) sjEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable {a L : ℕ} [NeZero a] [NeZero L]

lemma children_card (ho : Odd L) (X : Finset (Site a)) :
    (children L X).card ≤ X.card * Dg L := by
  let V := fun i => (univ : Finset (Site (a*L))).filter (fun x => parent a L x = i)
  have hs : children L X ⊆ X.biUnion V := by
    intro i hi
    exact mem_biUnion.mpr ⟨_,mem_child_chart.mp hi,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le_card_mul _ _ _ fun i _ => ?_)
  exact_mod_cast fibre_count ho i

lemma cl_card {ι μ : Type*} (q : ι → μ) (C : Finset (Finset ι ⊕ ι)) :
    (supp (cl q) C).card ≤ (∑ Y ∈ C.toLeft, Y.card) + C.toRight.card := by
  refine (show (supp (cl q) C).card ≤ ∑ i ∈ C, (cl q i).card from card_biUnion_le).trans ?_
  conv_lhs => rw [← toLeft_disjSum_toRight (u := C)]
  rw [sum_disjSum]
  simp only [cl,Sum.elim_inl,Sum.elim_inr,card_singleton,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  exact Nat.add_le_add_right (sum_le_sum fun _ _ => card_image_le) _

def fibreLoss (L : ℕ) := (2:ℝ)^(Dg L + Dg L)

lemma fibreLoss_one (L : ℕ) : 1 ≤ fibreLoss L := one_le_pow₀ one_le_two

lemma cost_cover (ho : Odd L) (C : Finset (Finset (Site (a*L)) ⊕ Site (a*L)))
    {p : ℝ} (hp : 0 ≤ p) {k : Pol (a*L) ℝ} (hn : ∀ Y, 0 ≤ k Y) :
    let X := supp (cl (parent a L)) C
    let S := children L X
    let I := units (parent a L) univ X \ occ C
    ((∏ Y ∈ C.toLeft, k Y) * p^C.toRight.card * 2^S.card) * 2^I.card ≤
      ∏ t ∈ C, Sum.elim (fun Y => fibreLoss L ^ Y.card * k Y) (fun _ => fibreLoss L * p) t := by
  intro X S I
  have hs : S.card ≤ ((∑ Y ∈ C.toLeft, Y.card) + C.toRight.card)*Dg L :=
    (children_card ho X).trans (Nat.mul_le_mul_right _ (cl_card _ _))
  have hi : I.card ≤ S.card := card_le_card fun x hx =>
    mem_child_chart.mpr (mem_filter.mp (mem_sdiff.mp hx).1).2
  have he : 2^S.card * 2^I.card ≤ fibreLoss L ^ ((∑ Y ∈ C.toLeft, Y.card) + C.toRight.card) := by
    rw [← pow_add,fibreLoss,← pow_mul,add_mul,Nat.mul_comm (Dg L)]
    exact pow_le_pow_right₀ one_le_two (by omega)
  rw [Step.prod_sum_elim,prod_mul_distrib,prod_pow_eq_pow_sum,prod_const,mul_pow,mul_assoc]
  refine (mul_le_mul_of_nonneg_left he
    (mul_nonneg (prod_nonneg fun _ _ => hn _) (pow_nonneg hp _))).trans_eq ?_
  rw [pow_add]; ring

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {γ : Measure Sm}
  {K : Activities (a*P.L)} {k : Pol (a*P.L) ℝ}

omit [NeZero P.L] in
theorem v_product (h : A.Critical g m) (he : P.A*ε ≤ 1) (n : ℕ)
    {X : Finset (Site a)} {φ f : Sm} (hp : φ ∈ periodicSet a) (hf : Direction A.S.rg.h X f)
    (I : Finset (Site (a*P.L))) (hi : ∀ x ∈ I, parent a P.L x ∈ X) :
    let F := fun t : ℝ => Extraction.wt (actual a A g m n (φ+t • f)).v I
    ContDiff ℝ 9 F ∧ Jn 9 F 0 ≤ 2^I.card := by
  have hh (x) (hx : x ∈ I) := v_jet h he n hp hf (hi x hx)
  let v := fun x (t : ℝ) => (actual a A g m n (φ+t • f)).v x
  have hv : ∀ x ∈ I, ContDiff ℝ 9 (v x) := fun x hx => (hh x hx).1
  refine ⟨contDiff_prod hv,(Jn_prod_le I hv 0).trans ?_⟩
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => Jn_nonneg ..) (fun x hx => (hh x hx).2)

variable (ha : 29 ≤ a) (h : A.Critical g m) (he : P.A * ε ≤ 1) (n : ℕ)
    (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (H : Strong A (27*P.κ) (27*P.κ'))
    (hm : Local K) (hk : ∀ Y, JetBd A.S.rg.h P.κ Y (K Y) (k Y)) (hn : ∀ Y, 0 ≤ k Y)
include ha h he law H hm hk hn

theorem integrated_jet (X : Finset (Site a)) :
    JetBd A.S.rg.h P.κ X (fun φ => (actual a A g m n φ).integrated γ
      (inNoise (L := P.L) ε φ K) X) (fluctCost a P.L (fibreLoss P.L) (pCost A) k X) := by
  unfold Slice.integrated 𝒮 fluctCost
  let v := fun φ => (actual a A g m n φ).v
  let p := fun φ => (actual a A g m n φ).p
  let E := fun u : Sm → ℂ => ∫ ζ, u ζ ∂γ
  refine JetBd.act (G := fun φ => wgt (parent a P.L) Adj univ E (v φ)
    (inNoise (L := P.L) ε φ K) (p φ)) (fun C _ hC _ => if_neg hC) ?_ X
  intro C _ ho _
  let Z := supp (cl (parent a P.L)) C
  have hc : occ C ⊆ children P.L Z := fun _ hx => mem_child_chart.mpr (mem_supp_cl hx)
  have ha' := jet_average (by omega) law H (factors A g m n K C) (factors_meas A g m n hm C)
    (mul_nonneg (prod_nonneg fun _ _ => hn _) (pow_nonneg (pCost_pos A).le _))
    (factors_jet h n hk hn ho hc)
  refine JetBd.mono ?_ (cost_cover P.odd C (pCost_pos A).le hn)
  intro φ hp f hf
  let I := units (parent a P.L) univ Z \ occ C
  have hi : ∀ x ∈ I, parent a P.L x ∈ Z := fun _ hx => (mem_filter.mp (mem_sdiff.mp hx).1).2
  obtain ⟨h₁,h₂⟩ := ha' φ hp f hf
  obtain ⟨h₃,h₄⟩ := v_product h he n hp hf I hi
  simp only [wgt,if_pos ho,E,v,p,Pi.mul_apply,Finset.prod_apply]
  refine ⟨h₁.mul h₃,(Jn_mul_le h₁ h₃ 0).trans ?_⟩
  refine (mul_le_mul h₂ h₄ (Jn_nonneg ..) ((Jn_nonneg ..).trans h₂)).trans_eq ?_
  exact mul_right_comm _ _ _

theorem step_jet (hR : 1 < diskRadius A) (X : Finset (Site a)) :
    JetBd A.S.rg.h P.κ X (fun φ => (actual a A g m n φ).output γ
      (inNoise (L := P.L) ε φ K) X)
      (stepCost a P.L (fibreLoss P.L) (pCost A) (diskRate (diskRadius A)) k X) := by
  refine actual_extract_jet ha h n hR γ _ ?_ (integrated_jet ha h he n law H hm hk hn) X
  have hf := zero_le_one.trans (fibreLoss_one P.L)
  refine fun Y => nact_nonneg ?_ Y
  rintro (W|i)
  · exact mul_nonneg (pow_nonneg hf _) (hn W)
  exact mul_nonneg hf (pCost_pos A).le

end
end ConformalPhi4.Volume
