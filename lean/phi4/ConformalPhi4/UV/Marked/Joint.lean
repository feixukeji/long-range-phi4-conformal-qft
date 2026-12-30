import ConformalPhi4.UV.Marked.Bounded
import ConformalPhi4.UV.Prefix.Expansion

/-! 对任一给定的比较方案，先在同一块长上选定理 D 的一组参数，
用调谐质量唯一性把实指数矩也传到归一化核。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {D : DCutoff} {t : ℝ → ℝ} {L : ℕ} {g m : ℝ} {ν : UV.Law}

def TorusJoint (D : DCutoff) (L : ℕ) (e g m : ℝ) (ν : UV.Law) :=
  ∀ f : Test, HasCompactSupport f → ∀ δ > (0:ℝ), ∀ᶠ k : ℕ × ℕ in atTop,
    ∀ᶠ q : ℕ in atTop, ∀ μ, D.IsCut (scalingDimension e) g m L k.1 k.2 q μ →
      |Abstract.lap μ f - Abstract.lap ν f| < δ

theorem joint_of_data {A : D.Dynamics P e} (s : SingleFormula D P e)
    (hc : A.Critical g m) (hg : 0 < g) (d : LimitData A g m ν) :
    TorusJoint D P.L e g m ν := by
  intro f hf δ hδ
  have h := d.moments.limit.2 f hf
  have h₂ := half_pos hδ
  filter_upwards [Metric.tendsto_nhds.mp h _ h₂] with k hn
  have hw := (d.first k.1 k.2).1
  have hi (q) : IsProbabilityMeasure (d.cut k.1 k.2 q) := by
    obtain ⟨_,_,_,_,_,_,hu,_⟩ := d.witness k.1 k.2 q
    exact hu
  have hu := cut_moments s hc hg (d.witness k.1 k.2)
  have hq := hu.2 f hf
  rw [← (hu.identify (d.first k.1 k.2).2).2 f hf] at hq
  filter_upwards [Metric.tendsto_nhds.mp hq _ h₂] with q hq μ hμ
  rw [hμ.unique (d.witness k.1 k.2 q),← Real.dist_eq]
  exact (dist_triangle ..).trans_lt ((add_lt_add hq hn).trans_eq (add_halves _))

theorem TorusJoint.amplitude (h : TorusJoint D L e g m ν) (hg : 0 < g)
    (hl : 0 < L) {a : ℝ} (ha : 0 < a) :
    TorusJoint (bump D a ha) L e (g/a^4) (m/a^2) (amplify a ν) := by
  intro f hf δ hδ
  have ht : HasCompactSupport (a • f : Test) := HasCompactSupport.smul_left (f := fun _ => a) hf
  filter_upwards [h _ ht δ hδ] with k hn
  filter_upwards [hn] with q hq μ hμ
  obtain ⟨u,hu⟩ := D.exists_cut (scalingDimension e) hl hg m k.1 k.2 q
  rw [hμ.unique (bump_cut ha hl hu),lap_amplify,lap_amplify]
  exact hq u hu


theorem TorusJoint.diagonal (h : TorusJoint D L e g m ν) : TorusLimit D L e g m ν := by
  intro f hf δ hδ
  have hdiag : Tendsto (fun n : ℕ => (n,n)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_id.prodMk tendsto_id
  exact hdiag.eventually (h f hf δ hδ)

theorem reference_joint (H₉ : BMSEstimatesOrder 9) (hs : Shape D t) :
    ∀ᶠ L : ℕ in atTop, ∀ P : Plan N, P.L = L → ComparisonPlan P →
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ ht : 0 < t ε,
        ∀ (B : (bump D (t ε) ht).Dynamics P ε) (m : ℝ),
        let g := (bump D (t ε) ht).center P.L ε
        B.Critical g m → ∃ ν, TorusJoint (bump D (t ε) ht) P.L ε g m ν := by
  filter_upwards [reference_data H₉ hs.nonzero] with L hl P he hp
  obtain ⟨σ,M,Q,hQ,b₁,b₂,hc⟩ := hl (he ▸ P.odd)
  have hL := he.trans hQ.symm
  filter_upwards [hc,(Volume.limit_input b₁ b₂ D).single,
    scaled_critical hs hL hp.medium hp.high (finiteExpansion_of_boosted D b₁ b₂)]
    with ε hε hsingle hscale ht B m g hm
  obtain ⟨A,ν,_,_,hh⟩ := hε
  obtain ⟨m',hm'⟩ := A.tune (D.center Q.L ε) (by
    rw [sub_self,abs_zero]; exact mul_nonneg (by norm_num) A.S.rg.ap.le)
  obtain ⟨d⟩ := hh _ _ hm' A.S.pos
  have ht' := (joint_of_data hsingle hm' A.S.pos d).amplitude A.S.pos Q.odd.pos ht
  have hm₀ := hm.2.2.2 _ (hscale ht A B m' hm').1
  refine ⟨amplify (t ε) ν,?_⟩
  unfold g
  rw [← hm₀,bump_center,hL]
  exact ht'

end
end ConformalPhi4.Flow.FC.UV.Marked
