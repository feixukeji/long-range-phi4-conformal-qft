import ConformalPhi4.Point.ActivityBall

/-! 非平移不变背景上带一个锚的直线。增量等于原有 B9/B11
直线的标记输出，给出其余标记存在时仍有效的半径和估计。 -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Dynamics Classical Joint
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
attribute [local irreducible] Dg
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m a b : ℝ} {A : D.Dynamics P ε} {u : Data A} {y : Blk}
  {U : PairPlan P} {n : ℕ} {K w : Family A}

lemma base_on_line (T : StepLine A.J.M P.odd (A.input g m n) K w y)
    (hK : values K = A.bulkInput g m n + u)
    (hs : SupportedOnPolymers P.L 0 (values K))
    (hw : SupportedOnPolymers P.L 0 (values w)) (z : ℂ) :
    stepBase A g m n (u + z • values w) = T.output z := by
  funext X φ
  by_cases hX : IsPoly P.L 1 X
  · refine Eq.trans ?_ (T.finite_output hs hw z hX φ).symm
    have e (Y) (ψ) : A.bulkInput g m n Y ψ + (u Y ψ + z * values w Y ψ) =
        perturb K w z Y ψ := by
      rw [← add_assoc]
      change (A.bulkInput g m n + u) Y ψ + z * values w Y ψ = _
      rw [← hK]
      rfl
    simp only [stepBase,corner,if_pos hX,zero_mul,add_zero,one_mul,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,e]
    rfl
  simp only [stepBase,corner,if_neg hX,StepLine.output,extractBackground]
  exact (extractionFor_supported _ _ _ _ _ _ _ _ X hX φ).symm

def increment (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (u v : Data A) :=
  stepBase A g m n (u+v) - stepBase A g m n u

def markRate (U : PairPlan P) :=
  Joint.Pair.responsePrice P.L P.K₀ U.CL U.es U.er

lemma markRate_pos (U : PairPlan P) : 0 < markRate U :=
  Joint.Pair.responsePrice_pos P.odd P.kp U.cp U.sp U.rp

structure LineBound (A : D.Dynamics P ε) (y : Blk) (u : Data A) : Prop where
  support : SupportedOnPolymers P.L 1 u
  regular : ∀ X, Regular (u X)
  anchored : Joint.At (up (L := P.L) y) u

variable (R : U.Ready D ε) (H : A.Critical g m)
    (hu : ActivityBall A 0 0 (2*P.κ) u a) (v : A.V y)

include R H hu in
theorem group_line (n : ℕ) :
    let F := increment A g m n u v.val
    (∀ z : ℂ, stepBase A g m n (u + z • v.val) - stepBase A g m n u = z • F) ∧
    LineBound A y F ∧
    (a ≤ U.β/4 → large A 1 11 P.κ F ≤ ENNReal.ofReal (markRate U * Anchored.size v)) := by
  intro F
  obtain ⟨K,hK⟩ := H.represents n
  obtain ⟨p,hp,fp,zp⟩ := hu.vector R.mode
  have hs : SupportedOnPolymers P.L 0 (values p) := hp.symm ▸ hu.support
  obtain ⟨hs₀,hf₀,hz₀⟩ := bulk_finite H R.source.small (K := K) hK
  let M := perturb K p 1
  have hM : values (A := A) M = A.bulkInput g m n + u := by
    rw [← show values (A := A) K = A.bulkInput g m n from hK,← hp]
    funext X φ; simp [M,values,perturb,Activity.add,Activity.smul]
  have hs' := perturb_supported hs₀ hs 1
  have hf' := perturb_global hf₀ fp 1
  have hz' := perturb_global_star hz₀ zp 1
  let q := A.representative v
  have eq : values q = v.val := rep_eq v
  have hq := Anchored.spec v
  have hsq : SupportedOnPolymers P.L 0 (values q) := eq.symm ▸ hq.support
  have haq : ∀ X, y ∉ X → ∀ φ, values q X φ = 0 := eq.symm ▸ hq.anchor
  have hfq : large A 0 0 (2*P.κ) (values q) ≠ ⊤ := by
    rw [eq]; exact ne_top_of_le_ne_top hq.field (large_double (.inl rfl))
  have hzq : Volume.star A 0 0 (values q) ≠ ⊤ := by rw [eq]; exact hq.star
  obtain ⟨⟨_,Q⟩,⟨_,_,_,Q'⟩,_⟩ := R.source.orbit A
  obtain ⟨h₀,hS⟩ := R.extract A
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  have hκ : 0 ≤ 2*P.κ := by linarith [P.κp]
  obtain ⟨T⟩ := Q.stepLine (K := M) (w := q) (u := A.input g m n)
    hκ A.alpha_nonneg P.odd hd A.S.pos A.radius_pos (H.couplings R.source.small n)
    hs' hsq hf' hfq haq
  have he (z : ℂ) := base_on_line T hM hs' hsq z
  simp only [eq] at he
  have ht : stepBase A g m n u = T.output 0 := by simpa using! he 0
  have hF : F = T.marked := by
    simpa only [one_smul] using! congrArg₂ (· - ·) (he 1) ht
  rw [hF]
  refine ⟨fun z => ?_,⟨T.supported_marked,T.regular_marked,T.off⟩,fun ha => ?_⟩
  · rw [he,ht]
    funext Y ψ
    exact (congrArg (· - T.output 0 Y ψ) (T.output_eq z Y ψ)).trans (add_sub_cancel_left _ _)
  have hG := (R.gates H (K := K) hK).1
  have hq' := along_total P.L A.S.rg.h A.S.rg.t (2*P.κ) U.src.K₂ U.src.C₂ (D.center P.L ε) K p 1
  have hu' : large A 0 0 (2*P.κ) (values p) ≤ ENNReal.ofReal (U.β/4) := by
    rw [hp]; exact hu.large_le.trans (ENNReal.ofReal_le_ofReal ha)
  have hsmall := hq'.1
  rw [norm_one,ENNReal.ofReal_one,one_mul] at hsmall
  have hg := hsmall.trans (Joint.Pair.quarter U.bp hG hu')
  have hr := Joint.Pair.raw_bound (L := P.L) (e := ε) Q hκ A.alpha_nonneg A.radius_pos T
    (H.couplings R.source.small n) Q' (no_noise A.J.M) A.S.pos hd A.double_scale
    hs' hsq haq hf' hfq hz' hzq U.src.large U.bp U.root h₀ hS P.κp.le
    (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num) (H.adm n) P.kp U.cp U.sp U.rp U.budget
  have hh := hr.2.2.2.1 hg
  have hraw : raw P.odd ε A.J.D.cov A.J.M.P (A.input g m n) M q (fun _ => 1) = T.marked :=
    (Joint.raw_eq T _).trans (Joint.response_one T)
  erw [hraw,mul_one] at hh
  rw [ENNReal.ofReal_mul (markRate_pos U).le,Anchored.size_eq]
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  change large A 0 0 (2*P.κ) (values q) ≤ _
  rw [eq]; exact large_double (Or.inl rfl)

end
end ConformalPhi4.Volume
