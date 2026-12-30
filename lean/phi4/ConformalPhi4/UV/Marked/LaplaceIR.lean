import ConformalPhi4.UV.Marked.Fixed
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! 在一维推前上用 Lévy 定理，再去掉实指数的截断。
每个深度只需它自己的二倍指数界。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open scoped ENNReal BoundedContinuousFunction
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {π : ℕ → UV.Law} {p : Test}

def clipExp (k : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (Real.exp x) (k:ℝ))
    (Real.continuous_exp.min continuous_const) k fun x => by
      rw [Real.norm_of_nonneg (le_min (Real.exp_pos x).le (by positivity))]
      exact min_le_right _ _

theorem clip_limit (H : Ready W w e) (hp : MeshLaw O π) (n : ℕ)
    (hf : HasCompactSupport p) (b : ℝ →ᵇ ℝ) :
    Tendsto (fun j => ∫ x, b (observe P e n p x) ∂law (H.volumeData O) j) atTop
      (𝓝 (∫ φ, b (φ p) ∂π n)) := by
  have := (hp n).1
  let X := observe P e n p
  let Y := fun φ : Field R3 => φ p
  have hx : Measurable X := observe_meas _ _ _ hf
  have hy : Measurable Y := (FieldBorel.cont_ev p).measurable
  let μ := fun j => law (H.volumeData O) j
  let u : ℕ → ProbabilityMeasure ℝ := fun j =>
    ⟨(μ j).map X,Measure.isProbabilityMeasure_map hx.aemeasurable⟩
  let v : ProbabilityMeasure ℝ := ⟨(π n).map Y,Measure.isProbabilityMeasure_map hy.aemeasurable⟩
  have ht : Tendsto u atTop (𝓝 v) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_
    have hc : HasCompactSupport (t • p : Test) := HasCompactSupport.smul_left (f := fun _ => t) hf
    have hu := hp.limit H n hc
    have hm : Measurable fun x : ℝ => Complex.exp ((t:ℂ) * x * Complex.I) := by fun_prop
    change Tendsto (fun j => charFun ((μ j).map X) t) atTop (𝓝 (charFun ((π n).map Y) t))
    simp only [charFun_apply_real,integral_map hx.aemeasurable hm.aestronglyMeasurable,
      integral_map hy.aemeasurable hm.aestronglyMeasurable]
    rw [show finiteChar (H.volumeData O) (fU (scalingDimension e) ((P.L:ℝ)^n)⁻¹ (t • p)) =
        fun j => fourier (μ j) (observe P e n (t • p)) from funext fun j => level_eq H O n j hc] at hu
    simpa only [observe_smul,fourier,phase,char,map_smul,smul_eq_mul,
      Complex.ofReal_mul,mul_comm Complex.I] using hu
  have hu := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht b
  change Tendsto (fun j => ∫ x, b x ∂(μ j).map X) atTop (𝓝 (∫ x, b x ∂(π n).map Y)) at hu
  simpa only [integral_map hx.aemeasurable b.continuous.aestronglyMeasurable,
    integral_map hy.aemeasurable b.continuous.aestronglyMeasurable] using hu

lemma clip_near (H : Ready W w e) (hp : MeshLaw O π) (n : ℕ)
    (hf : HasCompactSupport p) {k : ℕ} (hk : 0 < k) :
    dist (bareLimit H O n p) (∫ φ, clipExp k (φ p) ∂π n) ≤ bareLimit H O n (p+p) / k := by
  have h₂ : HasCompactSupport (p+p : Test) := hf.add hf
  refine le_of_tendsto_of_tendsto ((value_limit H O n hf).dist (clip_limit H hp n hf _))
    ((value_limit H O n h₂).div_const _) ?_
  filter_upwards [value_int H O n hf,value_int H O n h₂] with j hi hs
  let X := observe P e n p
  let μ := law (H.volumeData O) j
  have hx : Measurable X := observe_meas _ _ _ hf
  have hv : Integrable (fun x => clipExp k (X x)) μ :=
    ((clipExp k).integrable (μ.map X)).comp_measurable hx
  simp only [value_eq_integral]
  have hm (x) : clipExp k (X x) ≤ Real.exp (X x) := min_le_left _ _
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (integral_mono hv hi hm)),
    ← integral_sub hi hv,← integral_div]
  refine integral_mono (hi.sub hv) (hs.div_const _) fun x => ?_
  simp only [observe_add P e n hf hf,Real.exp_add]
  let a := Real.exp (X x)
  change a - min a (k:ℝ) ≤ a * a / k
  rw [le_div_iff₀ (by positivity : 0 < (k:ℝ))]
  rcases le_total a (k:ℝ) with h|h
  · rw [min_eq_left h]; nlinarith
  rw [min_eq_right h]; nlinarith [sq_nonneg (a-k)]

theorem laplace_ir (H : Ready W w e) (hp : MeshLaw O π) (n : ℕ) (hf : HasCompactSupport p) :
    Integrable (fun φ => Real.exp (φ p)) (π n) ∧ Abstract.lap (π n) p = bareLimit H O n p := by
  have := (hp n).1
  let F (k : ℕ) (φ : Field R3) := clipExp k (φ p)
  have hi (k) : Integrable (F k) (π n) :=
    ((clipExp k).integrable ((π n).map (fun φ : Field R3 => φ p))).comp_measurable (FieldBorel.cont_ev p).measurable
  have hn (k φ) : 0 ≤ F k φ := le_min (Real.exp_pos _).le (Nat.cast_nonneg _)
  have hu : Tendsto (fun k => ∫ φ, F k φ ∂π n) atTop (𝓝 (bareLimit H O n p)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (bareLimit H O n (p+p)))
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [dist_comm]
    exact clip_near H hp n hf hk
  have hx := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hu
  simp only [Function.comp_def,ofReal_integral_eq_lintegral_ofReal (hi _) (ae_of_all _ (hn _))] at hx
  have hh : (∫⁻ φ, ENNReal.ofReal (Real.exp (φ p)) ∂π n) =
      ENNReal.ofReal (bareLimit H O n p) := by
    refine tendsto_nhds_unique (lintegral_tendsto_of_tendsto_of_monotone
      (fun k => (hi k).aemeasurable.ennreal_ofReal) (ae_of_all _ fun φ i j hij =>
        ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hij))) ?_) hx
    refine ae_of_all _ fun φ => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp (φ p))] with k hk
    exact congrArg ENNReal.ofReal (min_eq_left hk).symm
  have ha : Integrable (fun φ => Real.exp (φ p)) (π n) :=
    ⟨(FieldBorel.cont_ev p).rexp.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)).mpr
        (hh.trans_lt ENNReal.ofReal_lt_top)⟩
  have hb := le_of_tendsto_of_tendsto tendsto_const_nhds hu
    (Eventually.of_forall fun k => integral_nonneg (hn k))
  rw [← ofReal_integral_eq_lintegral_ofReal ha (ae_of_all _ fun _ => (Real.exp_pos _).le)] at hh
  exact ⟨ha,ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => (Real.exp_pos _).le) hb |>.mp hh⟩

lemma limit_tr (H : Ready W w e) (O : Orbit P e) (n : ℕ) (z : R3) (hf : HasCompactSupport p) :
    bareLimit H O n (Smear.tr z p) = bareLimit H O n p := by
  choose π hp using fun i => weak_limit_of_theoremFData (H.hasData O (mesh_pos P i))
  have hc : HasCompactSupport (Smear.tr z p) := hf.comp_homeomorph (Homeomorph.subRight z)
  rw [← (laplace_ir H hp n hc).2,← (laplace_ir H hp n hf).2,Abstract.lap,Abstract.lap]
  conv_rhs => rw [← IR.stationary (hp n) (H.hasData O (mesh_pos P n)) z,
    integral_map (move_meas _).aemeasurable (FieldBorel.cont_ev p).rexp.aestronglyMeasurable]
  rfl

end
end ConformalPhi4.Flow.FC.UV.Marked
