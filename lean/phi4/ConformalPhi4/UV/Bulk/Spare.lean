import ConformalPhi4.UV.Bulk.Input

/-! B9、B11 直接给出两种协方差下共同的额外权。
比较时可先固定聚合物大小的上限，再让紫外深度趋于无穷。 -/
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open DCutoff BMS Tiling Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {O : Orbit P ε} {J : O.S.rg.Shell} {k : ℕ} {K w : ∀ X, Activity O.S.rg.σ O.S.rg.hσ X}

lemma line_zero (T : StepLine J.M P.odd (O.x k) K w FSp.Δ₀)
    (hK : (fun X => (K X).toFun) = input O J k)
    (hs : SupportedOnPolymers P.L 0 (fun X => K X))
    (hw : SupportedOnPolymers P.L 0 (fun X => w X)) :
    T.output 0 = output O J k := by
  have hd : 3-4*scalingDimension ε = ε := by unfold scalingDimension; ring
  have hc : -(3-ε)/2 = -(2*scalingDimension ε) := by unfold scalingDimension; ring
  have he (X) (φ) : perturb K w 0 X φ = input O J k X φ := by
    rw [← hK]
    change K X φ + 0 * w X φ = _
    rw [zero_mul,add_zero]
  funext Z φ
  by_cases hz : IsPoly P.L 1 Z
  · rw [T.finite_output hs hw 0 hz φ]
    have hf : fineActivity P.odd ε (perturb K w 0) φ =
        fun X ζ => if hX : ∀ x ∈ X, up (L := P.L) x ∈ Z then
          input O J k X (restrictSmooth O.S.rg.σ O.S.rg.hσ X ζ +
            shrinkField P.odd (scalingDimension ε) hX φ) else 0 := by
      funext X ζ; simp only [fineActivity,he]
    have hcoef : stepRCoef P.L ε J.D.cov J.M.P (O.x k) =
        fun X => extractR J.M.P (fun ζ => restrictSmooth O.S.rg.σ O.S.rg.hσ X ζ)
          ((O.x k).R X) (O.x k).g (O.x k).m
          ((P.L:ℝ)^(-(2*scalingDimension ε)) * J.D.cov.Cp 0) := by
      funext X
      rw [stepRCoef,hc]
    simp only [output,concreteK,if_pos hz,stepF₀,stepF₁,hd,id_eq]
    erw [hf,hcoef]
    rfl
  simp only [output,concreteK,if_neg hz,StepLine.output,extractBackground,extractionFor]
  erw [if_neg hz]

theorem spare (hp : ComparisonPlan P) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (O : Orbit P ε) (J : O.S.rg.Shell) (_ : bounded O J) (k : ℕ),
      globalFieldNorm P.L 1 10 O.S.rg.h P.κ (output O J k) ≤ ENNReal.ofReal 1 ∧
      globalZeroNorm P.L 1 10 O.S.rg.t (output O J k) ≤ ENNReal.ofReal 1 := by
  obtain ⟨CL,hCL,cL,hcL,es,hes,er,_,e₁,he₁,h₁⟩ := hp.w
  obtain ⟨B,hB,b,hb,t₀,_,R,_,e₂,he₂,h₂⟩ := hp.w'
  have hK₀ := P.kp
  let d := min b (min (es/B) ((1/2)/(P.K₀*B)))
  have hd : 0 < d := by unfold d; positivity
  have hd₀ : d ≤ b := min_le_left _ _
  have hd₁ : B*d ≤ es := by
    rw [mul_comm]; exact (le_div_iff₀ hB).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hd₂ : P.K₀*(B*d) ≤ 1/2 := by
    rw [← mul_assoc,mul_comm]
    exact (le_div_iff₀ (mul_pos hK₀ hB)).mp ((min_le_right _ _).trans (min_le_right _ _))
  filter_upwards [costs_small P B hd,eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds he₁),
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds he₂),
    eventually_power_le (P.K₀ * (CL/cL) * P.A) (by norm_num : (0:ℝ) < 1/2)
      (by norm_num : (0:ℝ)<1)] with ε he hε₁ hε₂ hε' O J hc k
  obtain ⟨K,hK⟩ := represents O J k hc
  have hz (X) : Regular (σ := O.S.rg.σ) (hσ := O.S.rg.hσ) (X := X) (fun _ => 0) :=
    Regular.const _
  let w := fun X => (hz X).choose
  have hw₀ (X) (φ) : w X φ = 0 := congrFun (hz X).choose_spec φ
  have hw : SupportedOnPolymers P.L 0 (fun X => w X) := fun X _ => hw₀ X
  have hv : globalFieldNorm P.L 0 0 O.S.rg.h P.κ (fun X => w X) ≠ ⊤ := by
    rw [show (fun X => (w X).toFun) = fun _ _ => 0 from funext fun X => funext (hw₀ X)]
    simp [globalFieldNorm,polymerNorm,fieldNorm]
  have hs : SupportedOnPolymers P.L 0 (fun X => K X) := by
    rw [hK]; exact stepInputK_supported _ (O.adm k).support
  have hi := input_bounds O J k hc he.1
  rw [← hK] at hi
  have hf := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) hi.1
  have ht := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) hi.2
  have hα : 0 ≤ fluctuationStrength P.L ε P.κ' :=
    mul_nonneg P.κ'p.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hΔ : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [O.S.sm.range.2]
  obtain ⟨T⟩ := (estimate O J).stepLine P.κp.le hα P.odd hΔ O.S.pos O.hpos
    (O.coupling6 he.1 k) hs hw hf hv (y := FSp.Δ₀) (fun X _ => hw₀ X)
  have hε := O.S.sm.range.1
  obtain ⟨L₁,S₁⟩ := h₁ ε ⟨hε,hε₁⟩ _ O.S.coupling_range J.D J.M
  obtain ⟨L₂,S₂⟩ := h₂ ε ⟨hε,hε₂⟩ _ O.S.coupling_range J.D J.M
  have hh := T.bounds L₁ S₁ L₂ S₂ P.κp.le hα
    (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num) (O.adm k) (O.coupling6 he.1 k)
    hs hw 0 (by simpa [lineSize] using! hf) (by simpa [lineSize] using! ht)
  erw [line_zero T hK hs hw] at hh
  have hr : (O.S.rg.t/O.S.rg.h)^9 ≤ 1 := by
    have ht : O.S.rg.t ≤ (P.L:ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le P.L1.le
        (by linarith [O.S.sm.range.2] : (3+ε)/4 ≤ 1)).trans_eq (Real.rpow_one _)
    have hp := O.S.pos
    have hcp := P.cp
    have hpow : (O.S.gbar ^ (1/4:ℝ))^9 = O.S.gbar ^ (9/4:ℝ) := by
      rw [← Real.rpow_mul_natCast hp.le]; congr 1; norm_num
    have hq : 0 ≤ O.S.rg.t := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hu := mul_le_mul (pow_le_pow_left₀ (div_nonneg hq P.cp.le)
      (div_le_div_of_nonneg_right ht P.cp.le) 9)
      (O.S.scales.upper_pow (by norm_num : (0:ℝ) ≤ 9/4)) (by positivity) (by positivity)
    have hv : O.S.rg.t / O.S.rg.h = O.S.rg.t / P.c * O.S.gbar ^ (1/4:ℝ) := by
      change O.S.rg.t / (P.c * O.S.gbar ^ (-(1/4):ℝ)) = _
      rw [Real.rpow_neg hp.le]; field_simp
    rw [hv,mul_pow,hpow]
    exact hu.trans (by rw [← mul_assoc]; exact he.2.1)
  let a := stepCost K w P.L ε O.S.gbar P.κ P.c P.K₀ B 0
  have hcost : a.1 ≤ ENNReal.ofReal d ∧ a.2 ≤ ENNReal.ofReal d := by
    obtain ⟨h₃,h₄⟩ := he.2.2 _ O.S.coupling_range
    have hv := ENNReal.ofReal_le_ofReal hr
    rw [ENNReal.ofReal_one] at hv
    simp only [a,stepCost,lineSize,norm_zero,ENNReal.ofReal_zero,zero_mul,add_zero]
    exact ⟨(add_le_add hi.1 le_rfl).trans h₃,(add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add hi.2
        ((mul_le_of_le_one_left zero_le hv).trans hi.1)) zero_le) le_rfl).trans h₄⟩
  have pay {u : ℝ≥0∞} (hu : u ≤ ENNReal.ofReal d) :
      ENNReal.ofReal B*u ≤ ENNReal.ofReal es :=
    (mul_le_mul_of_nonneg_left hu zero_le).trans
      (by rw [← ENNReal.ofReal_mul hB.le]; exact ENNReal.ofReal_le_ofReal hd₁)
  have done {u : ℝ≥0∞} (hu : u ≤ ENNReal.ofReal d) {x : ℝ} (hx : 0 < x) (hle : x ≤ P.A*ε) :
      ENNReal.ofReal P.K₀ * (ENNReal.ofReal B*u + ENNReal.ofReal (CL/(cL*x⁻¹))) ≤
        ENNReal.ofReal 1 := by
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hu (show 0 ≤ ENNReal.ofReal B from zero_le)) le_rfl) zero_le).trans ?_
    rw [← ENNReal.ofReal_mul hB.le,← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul hK₀.le]
    apply ENNReal.ofReal_le_ofReal
    simp only [Real.rpow_one,Real.rpow_zero,mul_one] at hε'
    rw [div_mul_eq_div_div,div_inv_eq_mul,mul_add]
    have h := mul_le_mul_of_nonneg_left hle (show 0 ≤ P.K₀*(CL/cL) by positivity)
    linarith only [hd₂,hε',h]
  exact ⟨(hh.1 (hcost.1.trans (ENNReal.ofReal_le_ofReal hd₀)) (pay hcost.1)).trans
      (done hcost.1 O.S.pos O.S.coupling_range.2),
    (hh.2 (hcost.2.trans (ENNReal.ofReal_le_ofReal hd₀)) (pay hcost.2)).trans
      (done hcost.2 (pow_pos O.S.pos _) ((pow_le_of_le_one O.S.pos.le
        (O.S.coupling_range.2.trans he.1) (by decide : (2:ℕ) ≠ 0)).trans O.S.coupling_range.2))⟩

end
end ConformalPhi4.Flow.FC.UV.Bulk
