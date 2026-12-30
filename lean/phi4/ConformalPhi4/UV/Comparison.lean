import ConformalPhi4.UV.Plans
import ConformalPhi4.UV.Bulk.Window

/-! 定理 D 与 F 的共同参数。比较项只含两端的有限截断，
无须预先给出极限律或无限体积的收敛速度。 -/
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
namespace ConformalPhi4.Flow.FC.UV
open BMS DCutoff
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

variable {ρ σ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {M : NoiseBasis σ} {Q : Plan M} {ε g m u : ℝ} {D : DCutoff} {t : ℝ → ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w ε} {O : Orbit P ε} {ν : Law}

/-- 左端只用有限个内部胞腔，右端为同一块长的参考环面。
在参考侧取两截断深度相等即可。 -/
def FiniteComparison (H : Ready W w ε) (O : Orbit P ε) (D : DCutoff) (g m : ℝ) :=
  ∀ f : Limit.Test, HasCompactSupport f → ∀ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ᶠ q : ℕ in atTop, ∀ μ, D.IsCut (scalingDimension ε) g m P.L n n q μ →
      ∀ᶠ j : ℕ in atTop, dist
        (finiteChar (H.volumeData O) (fU (scalingDimension ε) ((P.L:ℝ)^n)⁻¹ f) j)
        (char μ f) ≤ δ

theorem FiniteComparison.point (h : FiniteComparison H O D g m)
    (hl : D.IsLimit (scalingDimension ε) g m P.L ν) : PointComparison H O ν := by
  obtain ⟨c,v,hc,hv,hν,hweak⟩ := hl
  intro f hf δ hδ
  have hu : Tendsto (fun n => char (v n n) f) atTop (𝓝 (char ν f)) := by
    have hd : Tendsto (fun n : ℕ => (n,n)) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_id.prodMk tendsto_id
    exact (weak_char (fun i : ℕ × ℕ => (hv i.1 i.2).1) hν hweak f).comp hd
  have hd : 0 < δ/3 := by positivity
  filter_upwards [h f hf _ hd,Metric.tendsto_nhds.mp hu _ hd] with n hn hn'
  have hp (q) : IsProbabilityMeasure (c n n q) := by
    obtain ⟨_,_,_,_,_,_,h,_⟩ := hc n n q
    exact h
  have hq := weak_char hp (hv n n).1 (hv n n).2 f
  obtain ⟨q,h₁,h₂⟩ := (hn.and (Metric.tendsto_nhds.mp hq _ hd)).exists
  change dist (char (c n n q) f) (char (v n n) f) < _ at h₂
  filter_upwards [h₁ _ (hc _ _ _)] with j hj
  refine (dist_triangle4 _ (char (c n n q) f) (char (v n n) f) _).trans ?_
  linarith only [hj,h₂,hn']

/-- 只涉及同一 P 上的自治轨道与磨光轨道。参考侧初值取中心，
使用已经调谐的质量和在完整九阶范数下的轨道逼近。 -/
def MarkedEstimates (D : DCutoff) (t : ℝ → ℝ) (P : Plan N) :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {W : Thresholds P} {w : Weights} (H : Ready W w ε)
    (O : Orbit P ε), O.S.D.g = t ε • D.bump → 0 < O.g → O.Ten →
    ∀ (ht : 0 < t ε) (B : (bump D (t ε) ht).Dynamics P ε) (m : ℝ),
      let g := (bump D (t ε) ht).center P.L ε
      B.Critical g m → Tracks O B g m →
        BoxQuadratic H O ∧ FiniteComparison H O (bump D (t ε) ht) g m

theorem MarkedEstimates.window (U : Volume.PairPlan Q) (h : MarkedEstimates D t P) (he : P.L = Q.L)
    (hd : Shape D t) (hc : Matched D t N) (hP : ComparisonPlan P)
    (hb : PolymerComparison D t P) (hx : FiniteExpansion D Q) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ ν, Selected D Q U ε ν →
      Window (scalingDimension ε) ρ (amplify (t ε) ν) := by
  obtain ⟨_,_,_,hamp⟩ := hd.amplitude
  filter_upwards [h,hc.1.smoothWindow P,(hb.finite hP).tracks hP,hc.dynamics P,
    scaled_limit hd he hP.medium hP.high hx,
    Ioc_mem_nhdsGT (show (0:ℝ)<1/5 by norm_num)]
    with ε hs hw hbulk hdyn hlim hε
  intro ν hν
  obtain ⟨_,ht,_⟩ := hamp ε hε
  have hr := hν.reference.normalized Q.odd.pos ht
  obtain ⟨A,ha,_⟩ := hν
  obtain ⟨B⟩ := hdyn ht
  obtain ⟨m,hcrit,hl⟩ := hlim ht A B ν ha
  obtain ⟨W,w,H,g₁,g₂,μc,hg,hg',hu⟩ := hw
  refine ⟨g₁,g₂,μc,hg,hg',fun g hgi => ?_⟩
  obtain ⟨O,ho,hm,hd'⟩ := hu g hgi
  have hp : 0 < O.g := ho.symm ▸ hg.trans hgi.1
  obtain ⟨hT,htrack⟩ := hbulk O hd'
  obtain ⟨hq,hc'⟩ := hs H O hd' hp hT ht B m hcrit (htrack ht B _ m hcrit)
  have hv := (hc'.point hl).atCoupling hq hr.2.1 hr.1
  rwa [ho,hm] at hv

end
end ConformalPhi4.Flow.FC.UV
