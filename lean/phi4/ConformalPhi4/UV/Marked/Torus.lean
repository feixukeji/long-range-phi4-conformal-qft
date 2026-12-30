import ConformalPhi4.UV.Marked.Fixed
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

/-- 环面两重极限。q 的门限允许依赖 n。 -/
def TorusLimit (D : DCutoff) (L : ℕ) (e g m : ℝ) (ν : UV.Law) :=
  ∀ f : Test, HasCompactSupport f → ∀ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ᶠ q : ℕ in atTop, ∀ μ, D.IsCut (scalingDimension e) g m L n n q μ →
      |Abstract.lap μ f - Abstract.lap ν f| < δ

theorem torus_of_data {A : D.Dynamics P e} (s : SingleFormula D P e)
    (hc : A.Critical g m) (hg : 0 < g) (d : LimitData A g m ν) :
    TorusLimit D P.L e g m ν := by
  intro f hf δ hδ
  have hdiag : Tendsto (fun n : ℕ => (n,n)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_id.prodMk tendsto_id
  have h := (d.moments.limit.2 f hf).comp hdiag
  have h₂ := half_pos hδ
  filter_upwards [Metric.tendsto_nhds.mp h _ h₂] with n hn
  have hw := (d.first n n).1
  have hi (q) : IsProbabilityMeasure (d.cut n n q) := by
    obtain ⟨_,_,_,_,_,_,hu,_⟩ := d.witness n n q
    exact hu
  have hu := cut_moments s hc hg (d.witness n n)
  have hq := hu.2 f hf
  rw [← (hu.identify (d.first n n).2).2 f hf] at hq
  filter_upwards [Metric.tendsto_nhds.mp hq _ h₂] with q hq μ hμ
  rw [hμ.unique (d.witness n n q),← Real.dist_eq]
  exact (dist_triangle ..).trans_lt ((add_lt_add hq hn).trans_eq (add_halves _))

lemma lap_amplify (a : ℝ) (ν : UV.Law) (f : Test) :
    Abstract.lap (amplify a ν) f = Abstract.lap ν (a • f) := by
  rw [Abstract.lap,amplify,integral_map (amplitude_meas _).aemeasurable
    (FieldBorel.cont_ev _).rexp.aestronglyMeasurable]
  simp only [Abstract.lap,amplitude_ev]

theorem TorusLimit.amplitude (h : TorusLimit D L e g m ν) (hg : 0 < g)
    (hl : 0 < L) {a : ℝ} (ha : 0 < a) :
    TorusLimit (bump D a ha) L e (g/a^4) (m/a^2) (amplify a ν) := by
  intro f hf δ hδ
  have ht : HasCompactSupport (a • f : Test) := HasCompactSupport.smul_left (f := fun _ => a) hf
  filter_upwards [h _ ht δ hδ] with n hn
  filter_upwards [hn] with q hq μ hμ
  obtain ⟨u,hu⟩ := D.exists_cut (scalingDimension e) hl hg m n n q
  rw [hμ.unique (bump_cut ha hl hu),lap_amplify,lap_amplify]
  exact hq u hu

variable {σ : Mollifier R3} {M : NoiseBasis σ} {Q : Plan M}

theorem reference_data (H₉ : BMSEstimatesOrder 9) (hd : ∃ x, D.g x ≠ 0) :
    ∀ᶠ L : ℕ in atTop, Odd L → ∃ (σ : Mollifier R3) (M : NoiseBasis σ)
      (Q : Plan M), Q.L = L ∧ Volume.Boosted Q 27 ∧ Volume.Boosted Q 81 ∧
        ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ A : D.Dynamics Q ε, CommonData A := by
  obtain ⟨ρ,N,K,_,K₂,_,J,_,L₀,_,h⟩ :=
    jointFamily_of_BMS (bmsEstimatesOrder_nine_iff.mp H₉) hd
  filter_upwards [eventually_ge_atTop L₀] with L hl ho
  obtain ⟨Q,hQ,_,_,_,_,_,_wide,_U,_C,_hC,_B,_hB,_f,_S,_M,_a,_Hf,_r,_l,_hr,_hl',_u,hu,hq⟩ := h L hl ho
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), Volume.Boosted Q 27 ∧ Volume.Boosted Q 81 ∧
      ∃ A : D.Dynamics Q ε, CommonData A := by
    filter_upwards [Ioc_mem_nhdsGT hu] with ε hε
    obtain ⟨_,_,_,_,_,_,_,_,A,g₁,g₂,_,_,hg,ha⟩ := hq ε hε
    obtain ⟨g,hgi⟩ := exists_between hg
    obtain ⟨_,_,_,_,_,_,⟨_,b₁,b₂,hc⟩,_⟩ := ha g hgi
    exact ⟨b₁,b₂,A,hc⟩
  obtain ⟨_,hb,hb',_⟩ := he.exists
  exact ⟨ρ,N,Q,hQ,hb,hb',he.mono fun _ hx => hx.2.2⟩

theorem reference_torus (H₉ : BMSEstimatesOrder 9) (hs : Shape D t) :
    ∀ᶠ L : ℕ in atTop, ∀ P : Plan N, P.L = L → ComparisonPlan P →
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ ht : 0 < t ε,
        ∀ (B : (bump D (t ε) ht).Dynamics P ε) (m : ℝ),
        let g := (bump D (t ε) ht).center P.L ε
        B.Critical g m → ∃ ν, TorusLimit (bump D (t ε) ht) P.L ε g m ν := by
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
  have ht' := (torus_of_data hsingle hm' A.S.pos d).amplitude A.S.pos Q.odd.pos ht
  have hm₀ := hm.2.2.2 _ (hscale ht A B m' hm').1
  refine ⟨amplify (t ε) ν,?_⟩
  unfold g
  rw [← hm₀,bump_center,hL]
  exact ht'

end
end ConformalPhi4.Flow.FC.UV.Marked
