import ConformalPhi4.UV.Marked.Gaussian
import ConformalPhi4.UV.Marked.Interior

/-! 内部胞腔的多层高斯律。在中心区有完整的交叉协方差。
没有将全空间噪声代入相互作用积分。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open ProbabilityTheory Finset
open private second_moment from ConformalPhi4.Volume.Split
variable {s : SD} {j i : ℕ}

def Inside (γ : Measure Sm) (K : E3 → ℝ) (r : ℝ) :=
  Centered γ (K 0) ∧ ∀ x y : E3, ‖x‖ ≤ r →
    (∫ φ, (φ:E3 → ℝ) x * (φ:E3 → ℝ) y ∂γ) = K (x-y)

private lemma inside_layer (D : CD) (P : CPar) {L : ℕ} (ho : Odd L) (hl : 180 ≤ L)
    (N : Noise (fld P L ho) i) (he : N = Nz D P ho hl i) (A : Finset N.C)
    (ha : ∀ x : E3, ‖x‖ ≤ (L:ℝ)^(j-1) →
      N.nr (pointBlock i (((L:ℝ)^i)⁻¹ • x)) ⊆ A) :
    Inside (N.P.map (N.fs A)) (layerValue D L i) ((L:ℝ)^(j-1)) := by
  subst N
  let N := Nz D P ho hl i
  have hm := N.fs_meas A
  have he (x y : E3) :
      (∫ φ, (φ:E3 → ℝ) x * (φ:E3 → ℝ) y ∂N.P.map (N.fs A)) =
      ∫ ω, (N.fs A ω:E3 → ℝ) x * (N.fs A ω:E3 → ℝ) y ∂N.P :=
    integral_map hm.aemeasurable ((ev_meas_at x).mul (ev_meas_at y)).aestronglyMeasurable
  refine ⟨⟨⟨fun I => ⟨?_⟩⟩,fun x => ?_,fun x => ?_⟩,fun x y hx =>
    (he x y).trans (interior_moment D P ho hl i A x y (ha _ hx))⟩
  · have hv : Measurable (fun φ : Sm => I.restrict (φ:E3 → ℝ)) :=
      measurable_pi_lambda _ fun x => ev_meas_at _
    rw [Measure.map_map hv hm]
    exact ((Nz_isGaussianProcess D P ho hl i A).hasGaussianLaw I).isGaussian_map
  · rw [integral_map hm.aemeasurable (ev_meas_at x).aestronglyMeasurable]
    exact Nz_integral_eval D P ho hl i A x
  · simp only [sq]
    exact (he x x).le.trans (layer_diagonal D P ho hl i A x)

lemma inside_sum {μ ν : Measure Sm} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K J : E3 → ℝ} {r : ℝ} (hμ : Inside μ K r) (hν : Inside ν J r) :
    Inside ((μ.prod ν).map (fun p => p.2+p.1)) (fun x => J x + K x) r := by
  let ev (x : E3) (φ : Sm) := (φ:E3 → ℝ) x
  have h₁ (x) : MemLp (ev x) 2 μ := (hμ.1.gauss.hasGaussianLaw_eval x).memLp_two
  have h₂ (x) : MemLp (ev x) 2 ν := (hν.1.gauss.hasGaussianLaw_eval x).memLp_two
  let F (p : Sm × Sm) := p.2+p.1
  have hm : Measurable F := measurable_snd.add measurable_fst
  have he (x y : E3) :
      (∫ φ, ev x φ * ev y φ ∂(μ.prod ν).map F) =
      (∫ φ, ev x φ * ev y φ ∂ν) + ∫ φ, ev x φ * ev y φ ∂μ := by
    rw [integral_map (f := fun φ => ev x φ * ev y φ) hm.aemeasurable ((ev_meas_at x).mul (ev_meas_at y)).aestronglyMeasurable]
    have ht := second_moment (ev x) (ev y) (ev x) (ev y) 1 (h₁ _) (h₁ _) (h₂ _) (h₂ _)
      (hμ.1.mean x) (hμ.1.mean y)
    simp only [one_mul,one_pow] at ht
    rw [add_comm,← ht]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change (ev x z.2+ev x z.1)*(ev y z.2+ev y z.1) = _
    rw [add_comm,add_comm (ev y z.2)]
  refine ⟨⟨⟨fun I => ⟨?_⟩⟩,fun x => ?_,fun x => ?_⟩,fun x y hx =>
    (he x y).trans (congrArg₂ (·+·) (hν.2 x y hx) (hμ.2 x y hx))⟩
  · let v := fun φ : Sm => I.restrict (φ:E3 → ℝ)
    have hv : Measurable v := measurable_pi_lambda _ fun _ => ev_meas_at _
    have h₃ : IsGaussian (μ.map v) := (hμ.1.gauss.hasGaussianLaw I).isGaussian_map
    have h₄ : IsGaussian (ν.map v) := (hν.1.gauss.hasGaussianLaw I).isGaussian_map
    let G : ((I → ℝ) × (I → ℝ)) →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.snd ℝ _ _ + ContinuousLinearMap.fst ℝ _ _
    have heq : v ∘ F = G ∘ Prod.map v v := rfl
    change IsGaussian (((μ.prod ν).map F).map v)
    rw [Measure.map_map hv hm,heq,← Measure.map_map G.continuous.measurable (hv.prodMap hv),
      ← Measure.map_prod_map _ _ hv hv]
    infer_instance
  · rw [integral_map hm.aemeasurable (ev_meas_at x).aestronglyMeasurable]
    change (∫ p, ev x p.2 + ev x p.1 ∂μ.prod ν) = 0
    erw [integral_add ((h₂ x).integrable (by norm_num) |>.comp_snd μ)
      ((h₁ x).integrable (by norm_num) |>.comp_fst ν),integral_fun_snd (ev x),integral_fun_fst (ev x)]
    simp only [ev,hμ.1.mean,hν.1.mean,smul_zero,add_zero]
  · have hu := hμ.1.diag x
    have hv := hν.1.diag x
    simp only [sq] at hu hv ⊢
    exact (he x x).le.trans (add_le_add hv hu)

theorem roll_inside (v : VB s) (hj : i ≤ j) :
    Inside (roll v j i) (Aux.bands s.D s.L i) ((s.L:ℝ)^(j-1)) := by
  induction i with
  | zero =>
    rw [roll]
    let := sm_singletons
    refine ⟨⟨⟨fun I => ⟨?_⟩⟩,fun x => ?_,fun x => ?_⟩,fun x y _ => ?_⟩
    · have hm : Measurable (fun φ : Sm => I.restrict (φ:E3 → ℝ)) :=
        measurable_pi_lambda _ fun _ => ev_meas_at _
      rw [Measure.map_dirac' hm]; infer_instance
    · rw [integral_dirac]; rfl
    · rw [integral_dirac]
      change (0:ℝ)^2 ≤ _
      simp [Aux.bands]
    rw [integral_dirac]
    change (0:ℝ)*0 = _
    simp [Aux.bands]
  | succ i ih =>
    let N := v.B.N i
    let A := v.B.cells (boxes s.L j) i
    have ht := inside_layer s.D v.P s.odd s.large N (congrFun v.hN i) A
      (j := j) (fun _ hx => center_cells v.B s.odd s.large hj hx)
    have := Measure.isProbabilityMeasure_map (μ := N.P) (N.fs_meas A).aemeasurable
    have hh := inside_sum ht (ih (Nat.le_of_succ_le hj))
    have he : roll v j (i+1) = ((N.P.map (N.fs A)).prod (roll v j i)).map
        (fun p => p.2+p.1) := by
      have hu := Measure.map_prod_map N.P (roll v j i) (N.fs_meas A) measurable_id
      rw [Measure.map_id] at hu
      rw [hu,Measure.map_map (show Measurable (fun p : Sm × Sm => p.2+p.1) from measurable_snd.add measurable_fst)
        ((N.fs_meas A).prodMap measurable_id)]
      rfl
    have hk : Aux.bands s.D s.L (i+1) = fun x =>
        Aux.bands s.D s.L i x + layerValue s.D s.L i x := by
      funext x; rw [Aux.bands,sum_range_succ]; rfl
    rw [he,hk]
    exact hh

end
end ConformalPhi4.Flow.FC.UV.Marked
