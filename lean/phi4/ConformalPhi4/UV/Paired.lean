import ConformalPhi4.UV.Family
import ConformalPhi4.UV.Coupling.Norm

/-! 同一方案上的临界模型。参考律在所有磨光核之前选取，参考临界质量
也在选取磨光侧 g 之前选取。这里不预设任何比较结论。 -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV
open DCutoff BMS
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
variable {ρ σ : Mollifier R3} {N : NoiseBasis ρ} {M : NoiseBasis σ}
    {P : Plan N} {ε m : ℝ} {D : DCutoff} {t : ℝ → ℝ}
    {μ : ℝ → Law} {O : Orbit P ε} {J : O.S.rg.Shell}

/-- 两套估计已经给出的同一对壳的实际比较结论。 -/
structure Paired (O : Orbit P ε) (D : DCutoff) (J : O.S.rg.Shell) : Prop where
  shape : O.S.D.g = D.bump
  ten : O.Ten
  shell : ReferenceShell O D J
  coupled : ∀ k, k ≠ 0 → J.M.P.map (Coupling.linked O k) = (O.J k).M.P
  readouts : Bulk.readouts O J
  spare : Bulk.SpareAt O
  large : Coupling.Higher O
  average : ∀ n : ℕ, ∀ δ > (0:ℝ), ∀ᶠ k in atTop, ∀ X, Tiling.IsPoly P.L 0 X → X.card ≤ n →
    fieldNorm O.S.rg.h (2*P.κ) (Coupling.difference O J k X) ≤ ENNReal.ofReal δ

theorem paired_eventually (hP : ComparisonPlan P) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ O : Orbit P e, ∀ D J, O.S.D.g = DCutoff.bump D →
      ReferenceShell O D J → Paired O D J := by
  filter_upwards [hP.orbit,Coupling.higher hP,Coupling.second hP,Bulk.spare hP]
    with e ht hu hs hb O D J hg hj
  exact ⟨hg,ht O,hj,fun _ => hj.coupled hg,Coupling.readouts (hs O) hj hg,hb O,hu O,
    fun n _ => Coupling.average_limit (ht O) (hu O) hj hg n⟩

theorem Paired.tracks {A : D.Dynamics P ε} (he : A.S.rg = O.S.rg)
    (h : Paired O D (Transport.shell he A.J))
    (hc : A.Critical (D.center P.L ε) m)
    (hr : Bulk.localRem O (Transport.shell he A.J)) :
    Tracks O A (D.center P.L ε) m := by
  have hd := Bulk.step_limit h.readouts hr h.spare h.shell h.shape
  have ha := track_path he hc
  exact ⟨he,nonauto_vanishing ((Transport.shell he A.J).autonomous_bounds h.shell.budget)
    A.small P.large O.crit.box ha.1 ha.2 hd⟩

def PairedWindow (D : DCutoff) (P : Plan N) (ε : ℝ) (ν : Law) :=
  Normalized D (scalingDimension ε) ∧ Reference D P.L (scalingDimension ε) ν ∧
    ∃ (A : D.Dynamics P ε) (m : ℝ), A.Critical (D.center P.L ε) m ∧
    D.IsLimit (scalingDimension ε) (D.center P.L ε) m P.L ν ∧
    ∃ (W : Thresholds P) (w : Weights), Ready W w ε ∧
      ∃ g₁ g₂ : ℝ, ∃ μc : ℝ → ℝ, 0 < g₁ ∧ g₁ < g₂ ∧ ∀ g ∈ Ioo g₁ g₂,
        ∃ O : Orbit P ε, O.g = g ∧ O.m = μc g ∧
        (∃ he : A.S.rg = O.S.rg, Paired O D (Transport.shell he A.J)) ∧
        ∀ (a : ℝ) (ha : 0 < a), ∃! π, IR (scalingDimension ε) ρ g (μc g) ha π ∧
          ∀ z, π.map (UV.move z) = π

theorem Common.prepare (H₉ : BMSEstimatesOrder 9) (H₁₀ : BMSEstimatesOrder 10)
    (hd : Shape D t) (h : Common D M μ) (ρ : Mollifier R3) :
    ∃ N : NoiseBasis ρ, Matched D t N ∧ ∀ L₀ : ℕ, ∃ P : Plan N, L₀ ≤ P.L ∧
      ComparisonPlan P ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ ht : 0 < t ε,
        PairedWindow (bump D (t ε) ht) P ε (amplify (t ε) (μ ε)) := by
  obtain ⟨N,hN,hplan⟩ := smooth_plans H₉ H₁₀ hd ρ
  refine ⟨N,hN,fun l => ?_⟩
  obtain ⟨l₀,h₀⟩ := eventually_atTop.mp hplan
  obtain ⟨Q,hl,U,hq⟩ := h (max l l₀)
  obtain ⟨P,hL,hp,hs⟩ := h₀ Q.L ((le_max_right ..).trans hl) Q.odd
  have hx := expansion_of_selected (D := D) (Q := Q) (U := U) (hq.mono fun _ hs => ⟨_,hs⟩)
  obtain ⟨_,_,_,ha⟩ := hd.amplitude
  refine ⟨P,hL.symm ▸ (le_max_left ..).trans hl,hp,?_⟩
  filter_upwards [hq,hs,paired_eventually hp,hN.dynamics P,scaled_limit hd hL hp.medium hp.high hx,
    Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1/5)]
    with ε hv hw hpair hdyn hscale hε
  obtain ⟨_,ht,hn⟩ := ha ε hε
  have href := hv.reference.normalized Q.odd.pos ht
  rw [← hL] at href
  obtain ⟨A,ha,_⟩ := hv
  obtain ⟨B⟩ := hdyn ht
  obtain ⟨m,hc,hlim⟩ := hscale ht A B _ ha
  obtain ⟨W,w,H,a,b,μc,h₁,h₂,hg⟩ := hw.1
  refine ⟨ht,hn,href,B,m,hc,hlim,W,w,H,a,b,μc,h₁,h₂,fun g hgi => ?_⟩
  obtain ⟨O,ho,hm,hg⟩ := hg g hgi
  have he := same_rg (center_eq O.S ht hg) B
  refine ⟨O,ho,hm,⟨he,hpair O _ _ hg (reference_reindex ht hg B he)⟩,?_⟩
  rw [← hm,← ho]
  intro a ha
  have hh := H.hasData O ha
  obtain ⟨π,hπ⟩ := weak_limit_of_theoremFData hh
  change IR (scalingDimension ε) ρ O.g O.m ha π at hπ
  exact ⟨π,⟨hπ,hπ.stationary hh⟩,fun _ h => h.1.unique hπ⟩

/-- 两条附录估计单独足以选出共同的定理 D 律以及每个 ρ 的定理 F 区间。 -/
theorem pairedFamily_of_BMS (H₉ : BMSEstimatesOrder 9) (H₁₀ : BMSEstimatesOrder 10) :
    ∃ (D : DCutoff) (t : ℝ → ℝ) (σ : Mollifier R3) (M : NoiseBasis σ) (μ : ℝ → Law),
      Shape D t ∧ Common D M μ ∧ ∀ ρ : Mollifier R3,
        ∃ N : NoiseBasis ρ, Matched D t N ∧ ∀ L₀ : ℕ, ∃ P : Plan N, L₀ ≤ P.L ∧
          ComparisonPlan P ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ ht : 0 < t ε,
            PairedWindow (bump D (t ε) ht) P ε (amplify (t ε) (μ ε)) := by
  obtain ⟨D,t,hs⟩ := exists_shape
  obtain ⟨σ,M,μ,h⟩ := reference_of_nine H₉ hs.nonzero
  exact ⟨D,t,σ,M,μ,hs,h,h.prepare H₉ H₁₀ hs⟩

end
end ConformalPhi4.Flow.FC.UV
