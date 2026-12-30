import ConformalPhi4.Volume.Products
import ConformalPhi4.Volume.ScalarExtract

/-! B11 stability at each site, and propagation of the scalar regulator
bound under the complete step. -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Reblock Extraction Cluster Polymer Classical

local instance (priority := high) stabilityEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {γ : Measure Sm}
  {r : Sm → ℝ} {K : Sm → Activities (a*P.L)}

theorem actual_stable (ha : 29 ≤ a) (h : A.Critical g m) (n : ℕ) (he : P.A*ε ≤ P.cL) :
    StableBlocks P.κ (small a) (fun φ => (actual a A g m n φ).grouped)
      (fun φ => (actual a A g m n φ).factor) := by
  intro i T ht φ hp
  let l := upper rep i
  have hl : l.lev = 1 := rfl
  have hi : residue a l = i := reduce_rep i
  let z : Finset Blk → ℂ := fun W => if project a W ∈ T then -1 else 0
  have hz (W) (_ : W ∈ sm P.L l) : ‖z W‖ ≤ 2 * (P.cL * (D.center P.L ε)⁻¹) := by
    have hb : 1 ≤ P.cL * (D.center P.L ε)⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ A.S.pos,one_mul]
      exact A.S.range.2.trans he
    unfold z
    split_ifs <;> simp only [norm_zero,norm_neg,norm_one] <;> linarith
  have hs := (((A.J.H.extractionStability (1/64) (A.input g m n)
    (by norm_num) (by norm_num) (h.adm n)).2.2.1 l hl).2 z hz)
  let x := restrictSmooth A.S.rg.σ A.S.rg.hσ {l} φ
  have hb := value_fieldNorm (b := 4) (by norm_num) ((by rw [show ENNReal.ofReal 4 = 4 by norm_num]; exact hs) :
    fieldNorm A.S.rg.h P.κ (fun ψ : BMS.Field A.S.rg.σ A.S.rg.hσ {l} =>
      Complex.exp (-coarsePotential P.L ε A.J.D.cov (A.input g m n).g (A.input g m n).m ψ -
        ∑ W ∈ sm P.L l, z W * (localZero A g m n W l +
          stepF₁ P.L ε A.J.D.cov A.J.M.P (A.input g m n) W l ψ))) ≤ ENNReal.ofReal 4) x
  let s := actual a A g m n φ
  have hf : (∏ W ∈ T, s.factor W i) =
      Complex.exp (-(∑ W ∈ sm P.L l, z W * (localZero A g m n W l + localField A g m n φ W l))) := by
    have ht' : ((small a).filter (fun W => i ∈ W)).filter (· ∈ T) = T := by
      ext W; rw [mem_filter]; exact and_iff_right_of_imp (fun hw => ht hw)
    have hu := small_prod ha P.odd.pos l (fun W => if W ∈ T then s.factor W i else 1)
    rw [hi] at hu
    conv_rhs at hu => rw [← prod_filter]
    have hu' : (∏ W ∈ sm P.L l, if project a W ∈ T then s.factor (project a W) i else 1) =
        ∏ W ∈ T, s.factor W i := by
      refine hu.trans (prod_congr ?_ (fun _ _ => rfl))
      convert ht' using 1
      congr!
    rw [← hu',← sum_neg_distrib,Complex.exp_sum]
    refine prod_congr rfl fun W hw => ?_
    by_cases hw' : project a W ∈ T
    · simp only [z,if_pos hw',neg_mul,one_mul,neg_neg]
      have hF := actual_extract ha h n hp hl hw
      rw [← hF, Slice.blockF,hi]; rfl
    simp [z,hw']
  dsimp only
  rw [hf,actual_grouped A g m n hp,← Complex.exp_add,← sub_eq_add_neg]
  have hG : largeReg P.κ x = siteG P.κ φ i := by
    unfold x
    rw [largeReg_restrictSmooth,prod_singleton]; rfl
  rw [hG] at hb
  exact hb

variable (ha : 29 ≤ a) (h : A.Critical g m) (n : ℕ)
    (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (H : Strong A (81*P.κ) (81*P.κ')) (hr : HasPowers γ r) (hk : NoiseBound a A r K)
    (hl : NoiseLocal a P.L K)
include ha h law H hr hk hl

theorem integrated_growth (X : Finset (Site a)) :
    Growth P.κ X (fun φ => (actual a A g m n φ).integrated γ (K φ) X) := by
  unfold Slice.integrated 𝒮 Extraction.act
  apply Growth.sum
  intro C hc
  have hs := (mem_filter.mp hc).2
  by_cases ho : Ok Adj C
  · have hx : U C.toLeft ⊆ children P.L X := by
      intro x hx
      rw [mem_child_chart,← hs]
      exact mem_supp_cl (mem_union_left _ hx)
    obtain ⟨B,hB,hb⟩ := product_bound (by omega) h n law H hr hk hl C.toLeft C.toRight ho.1 X hx
    choose c hc' h' using vp_bound (a := a) h n
    let S := units (parent a P.L) univ X \ occ C
    refine ⟨B * ∏ i ∈ S, c i,mul_nonneg hB (prod_nonneg fun i _ => hc' i),fun φ hp => ?_⟩
    simp only [wgt,if_pos ho,hs,Extraction.wt,norm_mul,norm_prod]
    rw [mul_right_comm B]
    exact mul_le_mul (hb φ hp).2
      (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => (h' i φ).1))
      (prod_nonneg (fun _ _ => norm_nonneg _)) (mul_nonneg hB (reg_pos ..).le)
  simp only [wgt,if_neg ho]
  exact Growth.zero _ _

theorem output_growth (he : P.A*ε ≤ P.cL) (X : Finset (Site a)) :
    Growth P.κ X (fun φ => (actual a A g m n φ).output γ (K φ) X) := by
  have hs := (actual_stable ha h n he).extract (fun _ _ _ => Complex.exp_ne_zero _)
    (K := fun φ => (actual a A g m n φ).integrated γ (K φ))
    (integrated_growth ha h n law H hr hk hl) univ X
  have hv (φ : Sm) (i : Site a) : (actual a A g m n φ).vac i = (actual a A g m n 0).vac i := by
    simp only [Slice.vac,actual,Slice.initial]
  unfold Slice.output
  simp_rw [hv]
  exact hs.const_mul ((∏ i ∈ X, (actual a A g m n 0).vac i)⁻¹)

end
end ConformalPhi4.Volume
