import ConformalPhi4.UV.Coupling.Segment
import ConformalPhi4.UV.Bulk.Input

/-! 移动的调节子无须共同的逐点上界。除去两端的调节子后作支配收敛，
再用 B1 与 Cauchy–Schwarz 给出原积分的收敛。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling JetN
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

theorem weighted_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℕ → Ω → ℂ} {w : ℕ → Ω → ℝ} {B C M : ℝ}
    (hm : ∀ k, Measurable (f k)) (hw : ∀ k, Measurable (w k)) (hp : ∀ k x, 0 < w k x)
    (hi : ∀ᶠ k in atTop, Integrable (fun x => (w k x)^2) μ ∧ (∫ x, (w k x)^2 ∂μ) ≤ M)
    (hb : ∀ k x, ‖f k x‖ ≤ B * w k x)
    (he : ∀ x, ∀ r > (0:ℝ), ∀ᶠ k in atTop, ‖f k x‖ ≤ r*C*w k x) :
    Tendsto (fun k => ∫ x, f k x ∂μ) atTop (𝓝 0) := by
  let g := fun k x => ‖f k x‖ / w k x
  have hgm (k) : Measurable (g k) := (hm k).norm.div (hw k)
  have hn (k x) : 0 ≤ g k x := div_nonneg (norm_nonneg _) (hp k x).le
  have hg (k x) : g k x ≤ B := (div_le_iff₀ (hp k x)).mpr (hb k x)
  have ht (x) : Tendsto (fun k => g k x) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hd
    have hc : 0 < |C|+1 := by positivity
    filter_upwards [he x _ (div_pos hd hc)] with k hk
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (hn k x)]
    refine ((div_le_iff₀ (hp k x)).mpr hk).trans_lt ?_
    rw [div_mul_eq_mul_div,div_lt_iff₀ hc]
    nlinarith [le_abs_self C]
  have hu : Tendsto (fun k => ∫ x, (g k x)^2 ∂μ) atTop (𝓝 0) := by
    have hlim : ∀ᵐ x ∂μ, Tendsto (fun k => (g k x)^2) atTop (𝓝 0) :=
      ae_of_all _ fun x => by simpa using (ht x).pow 2
    have h₀ := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0:ℝ)) (F := fun k x => (g k x)^2)
      (fun _ => B^2) (fun k => ((hgm k).pow_const 2).aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hn k x) (hg k x) _) hlim
    simpa using h₀
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h₀ := hu.sqrt.mul_const (Real.sqrt M)
  rw [Real.sqrt_zero,zero_mul] at h₀
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h₀
  filter_upwards [hi] with k hk
  have hl : MemLp (g k) 2 μ := MemLp.of_bound (hgm k).aestronglyMeasurable B
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hn k x)]; exact hg _ _)
  obtain ⟨ha,hb'⟩ := Source.weighted (G := w k) hl le_rfl (fun x => (hp k x).le) hk.1 hk.2
  refine (norm_integral_le_of_norm_le ha (ae_of_all _ fun x => ?_)).trans hb'
  rw [abs_of_nonneg (hn k x)]
  exact (div_mul_cancel₀ _ (hp k x).ne').symm.le

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk}

def weight (P : Plan N) (X : Finset Blk) (ζ : Sm) :=
  largeReg P.κ (restrictSmooth 6 (by decide) X ζ)

theorem weight_meas (P : Plan N) (X : Finset Blk) : Measurable (weight P X) := by
  unfold weight
  simp_rw [largeReg_restrictSmooth]
  exact Finset.measurable_prod _ fun x _ => (measurable_const.mul
    (Finset.measurable_sum _ fun a _ => qI_meas x (pa_meas a))).exp

def Second (O : Orbit P ε) :=
  ∀ (J : O.S.rg.Shell) X, IsPoly P.L 0 X →
    Integrable (fun ζ => (weight P X ζ)^2) J.M.P ∧
    (∫ ζ, (weight P X ζ)^2 ∂J.M.P) ≤ 2^X.card

theorem second (hp : ComparisonPlan P) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ O : Orbit P e, Second O := by
  obtain ⟨a,b,c,e,he,h⟩ := hp.enlarged
  filter_upwards [Ioc_mem_nhdsGT he] with ε hε O J X hx
  let R := fun ζ => largeReg (10*P.κ) (restrictSmooth 6 (by decide) X ζ)
  obtain ⟨hi,_,_,hb,_⟩ := (h ε hε _ O.S.coupling_range J.D J.M).regulator X 0 hx.2 0
  have hz : gradientEnergy (0 : BMS.Field 6 (by decide) X) = 0 := by
    simp [gradientEnergy]
  simp only [add_zero,largeReg,hz,mul_zero,Real.exp_zero,mul_one] at hi hb
  have hle (ζ) : (weight P X ζ)^2 ≤ R ζ := by
    have hn : 0 ≤ gradientEnergy (restrictSmooth 6 (by decide) X ζ) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp
    unfold weight R largeReg
    rw [pow_two,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [P.κp]
  have hi' : Integrable (fun ζ => (weight P X ζ)^2) J.M.P :=
    hi.mono' ((weight_meas P X).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ζ => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle ζ)
  exact ⟨hi',(integral_mono hi' hi hle).trans hb⟩

def both (O : Orbit P ε) (X : Finset Blk) (k : ℕ) (ζ : Sm) :=
  weight P X ζ + weight P X (linked O k ζ)

theorem both_sq (h : Second O) (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump)
    (hx : IsPoly P.L 0 X) :
    ∀ᶠ k in atTop, Integrable (fun ζ => (both O X k ζ)^2) J.M.P ∧
      (∫ ζ, (both O X k ζ)^2 ∂J.M.P) ≤ 4 * 2^X.card := by
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hm : Measurable (linked O k) := smooth_meas _ _
  have hw := weight_meas P X
  obtain ⟨hi,hb⟩ := h J X hx
  obtain ⟨hi',hb'⟩ := h (O.J k) X hx
  rw [← hj.coupled hg hk.ne'] at hi' hb'
  rw [integral_map hm.aemeasurable ((hw.pow_const 2).aestronglyMeasurable)] at hb'
  have hv : Integrable (fun ζ => (weight P X (linked O k ζ))^2) J.M.P := hi'.comp_measurable hm
  have hu (ζ) : (both O X k ζ)^2 ≤ 2*((weight P X ζ)^2 + (weight P X (linked O k ζ))^2) := by
    unfold both; nlinarith [sq_nonneg (weight P X ζ-weight P X (linked O k ζ))]
  have ha := (hi.add hv).const_mul (2:ℝ)
  have h₀ : Integrable (fun ζ => (both O X k ζ)^2) J.M.P :=
    ha.mono' ((hw.add (hw.comp hm)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ζ => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hu ζ)
  refine ⟨h₀,(integral_mono h₀ ha hu).trans ?_⟩
  simp only [Pi.add_apply,integral_const_mul,integral_add hi hv]
  change (∫ ζ, (weight P X (linked O k ζ))^2 ∂J.M.P) ≤ _ at hb'
  linarith

end
end ConformalPhi4.Flow.FC.UV.Coupling
