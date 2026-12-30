import ConformalPhi4.UV.Marked.Torus

/-! 在同一参考环面序列上，Compare 与两端去体积实矩的逐点比较等价。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {D : DCutoff} {g m : ℝ} {ν : UV.Law}

def ScalarLimit (H : Ready W w e) (O : Orbit P e) (ν : UV.Law) :=
  ∀ p : Test, HasCompactSupport p →
    Tendsto (fun n => bareLimit H O n p) atTop (𝓝 (Abstract.lap ν p))

theorem TorusLimit.iff (h : TorusLimit D P.L e g m ν) (hg : 0 < g) :
    Compare H O D g m ↔ ScalarLimit H O ν := by
  constructor
  · intro hu f hf
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have ht := half_pos hδ
    filter_upwards [hu f hf _ ht,h f hf _ ht] with n hn hn'
    obtain ⟨q,hq,hq'⟩ := (hn.and hn').exists
    obtain ⟨μ,hμ⟩ := D.exists_cut (scalingDimension e) P.odd.pos hg m n n q
    have he := le_of_tendsto (((value_limit H O n hf).sub_const (Abstract.lap μ f)).abs)
      (hq μ hμ)
    rw [Real.dist_eq]
    exact (abs_sub_le _ (Abstract.lap μ f) _).trans_lt
      ((add_lt_add_of_le_of_lt he (hq' μ hμ)).trans_eq (add_halves _))
  intro hu f hf δ hδ
  have ht : 0 < δ/3 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp (hu f hf) _ ht,h f hf _ ht] with n hn hn'
  filter_upwards [hn'] with q hq μ hμ
  filter_upwards [Metric.tendsto_nhds.mp (value_limit H O n hf) _ ht] with j hj
  rw [← Real.dist_eq]
  have he := hq μ hμ
  rw [← Real.dist_eq,dist_comm] at he
  exact (dist_triangle4 _ (bareLimit H O n f) (Abstract.lap ν f) _).trans
    (by linarith only [hn,hj,he])


theorem ScalarLimit.of_ratios
    (h : ∀ f : Test, HasCompactSupport f → ∀ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop,
        ∃ᶠ j in atTop, |sourceRatio H O n j f - Abstract.lap ν f| ≤ δ) :
    ScalarLimit H O ν := by
  intro f hf
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hd := half_pos hδ
  filter_upwards [h f hf _ hd] with n hn
  have hu := Metric.tendsto_nhds.mp (value_limit H O n hf) _ hd
  obtain ⟨j,hj,hj',he⟩ := (hn.and_eventually (hu.and (value_eq H O n hf))).exists
  rw [← he,← Real.dist_eq] at hj
  exact (dist_triangle _ (value H O n j f) _).trans_lt
    ((add_lt_add_of_lt_of_le (by rw [dist_comm]; exact hj') hj).trans_eq (add_halves _))

end
end ConformalPhi4.Flow.FC.UV.Marked
