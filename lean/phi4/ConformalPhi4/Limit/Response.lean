import ConformalPhi4.Limit.Adjoint
import ConformalPhi4.Limit.Bounds

/-! 识别变化项的归一化，继而在同一 q 上相减后的右端整体取极限。
没有在无穷体积定义未减去的真空二阶导数。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open BMS.FluctuationLaw (smearSource)
open Ward1 (DD)

variable {D : DCutoff} {Δ g μ : ℝ} {L n m q : ℕ} {γ : Measure Sm} {f k : Test}
  {ν : Law}

theorem cut_response (hL : 1 ≤ L) (hg : 0 < g) (h : D.IsCut Δ g μ L n m q ν)
    (law : D.Gaussian Δ L (n+m) q γ) (hf : HasCompactSupport f) (k : Test) :
    let j := bareSource ((L:ℝ)^n) Δ
    response ν f k =
      avg γ (gibbs D Δ g μ (side L (n+m) q) (j f)) (smearSource (j k)) := by
  intro j
  let a := side L (n+m) q
  let V := fun φ => -D.V Δ g μ a φ
  have hl := (cut_laplace hL hg h law hf).2
  obtain ⟨γ',T,hγ,hm,hT,hi,_,he⟩ := h
  have ht := hγ.unique law
  subst γ'
  have := law.1
  have hx : (fun φ => T φ k * Real.exp (T φ f)) =ᵐ[γ.tilted V]
      fun φ => smearSource (j k) φ * Real.exp (smearSource (j f) φ) := by
    have hp := pow_pos (by exact_mod_cast hL : 0 < (L:ℝ)) n
    filter_upwards [(tilted_absolutelyContinuous γ V).ae_le hT] with φ hφ
    exact congrArg₂ (· * ·) ((hφ k).trans (bareSource_smear hp Δ k φ).symm)
      (congrArg Real.exp ((hφ f).trans (bareSource_smear hp Δ f φ).symm))
  have hZ : (∫ φ, Real.exp (V φ) ∂γ) ≠ 0 := (integral_exp_pos hi).ne'
  have mm : Measurable (fun φ : Field R3 => φ k * Real.exp (φ f)) :=
    (FieldBorel.cont_ev k).measurable.mul (FieldBorel.cont_ev f).measurable.exp
  have hn : mixedMoment ν f k =
      (∫ φ, gibbs D Δ g μ a (j f) φ * smearSource (j k) φ ∂γ) /
        ∫ φ, Real.exp (V φ) ∂γ := by
    rw [mixedMoment,he,integral_map hm.aemeasurable mm.aestronglyMeasurable,
      integral_congr_ae hx,integral_tilted,← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    simp only [smul_eq_mul,gibbs,Real.exp_add,V]
    ring
  rw [response,hn,Abstract.lap,hl,div_div_div_cancel_right₀ hZ]
  rfl

def bandFunction (D : DCutoff) (Δ : ℝ) (L M q : ℕ) (C : Sm) :=
  ∀ x, (C : E3 → ℝ) x = ∑' z : DCutoff.Grid,
    D.P Δ ((L:ℝ)^M)⁻¹ 1 (euclid x + shift (side L M q) z)

def difference (D : DCutoff) (Δ g μ : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (n m q : ℕ) (γ : Measure Sm) (C : Sm) (α : ℝ) (b : R3) (f : Test) :=
  let a := side L (n+m) q
  let Λ := (L:ℝ)^n
  let ha := side_positive hL (n+m) q
  let v := truncated ha α (Λ⁻¹ • b)
  let s := sigma ha α (Λ⁻¹ • b)
  let K := DD v (fun y => Δ * s y) C
  let W := gibbs D Δ g μ a
  let j := bareSource Λ Δ f
  let c := D.P Δ 0 1 0
  let p := D.P Δ ((L:ℝ)^(n+m))⁻¹ 1 0
  (avg γ (W j) (transport Δ g μ c s) - avg γ (W 0) (transport Δ g μ c s)) +
    Δ * (c-p) * (avg γ (W j) (diagonalV g μ c s) - avg γ (W 0) (diagonalV g μ c s)) +
    1/2 * sourcePair j K - cross γ (W j) g μ c (cellWeight a) j K +
    1/2 * (avg γ (W j) (pairV g μ c (cellWeight a) K) -
            avg γ (W 0) (pairV g μ c (cellWeight a) K))

theorem response_eq_difference (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) (hg : 0 < g)
    (h : D.IsCut Δ g μ L n m q ν) (law : D.Gaussian Δ L (n+m) q γ)
    (hf : HasCompactSupport f) (ht : ∀ x ∈ tsupport f, (L:ℝ)^n * ‖x‖ ≤ side L (n+m) q/8)
    {α : ℝ} {b : R3} (hk : ∀ x, k x = dual Δ α b f x) {C : Sm}
    (hC : bandFunction D Δ L (n+m) q C) :
    response ν f k = difference D Δ g μ hL n m q γ C α b f := by
  have hp := pow_pos (by exact_mod_cast hL : 0 < (L:ℝ)) n
  obtain ⟨C',hC',he⟩ := subtracted_ward hL hd hg law (bareSource_BC hp Δ hf) μ α
    (((L:ℝ)^n)⁻¹ • b)
  have e : C' = C := Subtype.ext (funext fun x => (hC' x).trans (hC x).symm)
  subst C'
  rw [cut_response hL hg h law hf k]
  have heq := funext (variation_scaled (side_positive hL (n+m) q) hp α b ht hk)
  rw [← heq]
  exact he

lemma inside_eventually (hL : 1 ≤ L) (n m : ℕ) (hf : HasCompactSupport f) :
    ∀ᶠ q in atTop, ∀ x ∈ tsupport f, (L:ℝ)^n * ‖x‖ ≤ side L (n+m) q/8 := by
  obtain ⟨R,hR⟩ := hf.isBounded.subset_closedBall (0:R3)
  obtain ⟨q,hq⟩ := exists_nat_gt (8*R)
  filter_upwards [eventually_ge_atTop q] with i hi
  intro x hx
  have hx' := Metric.mem_closedBall.mp (hR hx)
  rw [dist_zero_right] at hx'
  have hv : (q:ℝ) ≤ i := by exact_mod_cast hi
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  rw [side,pow_add,le_div_iff₀ (by norm_num)]
  refine le_trans ?_ (show ((i:ℝ)+3) * ((L:ℝ)^n) ≤ _ from ?_)
  · rw [mul_assoc,mul_comm (_+_)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)

variable {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N} {ε : ℝ}
  {A : D.Dynamics P ε}

theorem volume_ward (h : SingleFormula D P ε) (hc : A.Critical g μ) (hg : 0 < g)
    {u : ℕ → Law} (hu : ∀ q, D.IsCut (BMS.scalingDimension ε) g μ P.L n m q (u q))
    [IsProbabilityMeasure ν] (hw : WeakLim u atTop ν)
    {γ : ℕ → Measure Sm} (law : ∀ q, D.Gaussian (BMS.scalingDimension ε) P.L (n+m) q (γ q))
    {C : ℕ → Sm} (hC : ∀ q, bandFunction D (BMS.scalingDimension ε) P.L (n+m) q (C q))
    (hf : HasCompactSupport f) {α : ℝ} {b : R3}
    (hk : ∀ x, k x = dual (BMS.scalingDimension ε) α b f x) :
    Tendsto (fun q => difference D (BMS.scalingDimension ε) g μ P.odd.pos n m q
      (γ q) (C q) α b f) atTop (𝓝 (response ν f k)) := by
  have : ∀ q, IsProbabilityMeasure (u q) := by
    intro q
    obtain ⟨_,_,_,_,_,_,hp,_⟩ := hu q
    exact hp
  have ht := ((cut_moments h hc hg hu).mixed hw hf (dual_compact hf hk)).2.2
  exact ht.congr' ((inside_eventually P.odd.pos n m hf).mono fun q hq =>
    response_eq_difference P.odd.pos (dim_lower A) hg (hu q) (law q) hf hq hk (hC q))

theorem special_along {v : ℕ → ℕ → Law} [∀ i, IsProbabilityMeasure (Function.uncurry v i)]
    [IsProbabilityMeasure ν] {Z : Test → ℝ}
    (hl : LaplaceLimit (Function.uncurry v) atTop Z)
    (hw : WeakLim (Function.uncurry v) atTop ν) (b : R3)
    (hf : HasCompactSupport f) (hk : ∀ x, k x = deltaStar Δ b f x) :
    Abstract.Along ν f k (fun n m => response (v n m) f k) :=
  Abstract.along_of_joint (hl.mixed hw hf (dual_compact hf
    (fun x => (hk x).trans (dual_special Δ b f x).symm))).2.2

end
end ConformalPhi4.Limit
