import ConformalPhi4.WardPointFamily
import ConformalPhi4.WardSlopeRuns
import ConformalPhi4.WardDefectSpectral
import ConformalPhi4.WardDefectEval
import ConformalPhi4.WardProjectionRead

/-! The simultaneously projected trajectories and the spectral
contact estimates use a single interval chosen before the tests. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling
set_option maxHeartbeats 1600000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {ε K K₂ J C B : ℝ} {A : D.Dynamics P ε} {g m : ℝ}
open Volume Dynamics

abbrev OrbitConditions (D : DCutoff) (N : NoiseBasis ρ) :=
  ∀ {P : Plan N} {ε : ℝ}, D.Dynamics P ε → ℝ → ℝ → Prop

def Prepared (D : DCutoff) (P : Plan N) (R : OrbitConditions D N) :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (g m : ℝ), A.Critical g m → 0 < g →
    Frame.MobileLaws A g m ∧ Frame.MobileFloor A g m ∧ R A g m

def SpectralFamily (D : DCutoff) (P : Plan N) (K K₂ J : ℝ) (R : OrbitConditions D N) : Prop :=
  ∃ U : PairPlan P, ∃ C > (0:ℝ), ∃ B > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioc 0 ε₀,
    RegionSmall P B ε ∧ PointGap P C B ε ∧ Gaps P C B ε ∧ D.RestBound P 10 ε B ∧
    ProjectionEstimate D P ε J P.starCost ∧
    EvenEstimate D P ε (evenPrice P.c P.G K) P.starCost ∧
    OddEstimate D P ε (oddPrice P.c P.G K) P.starCost ∧
    ∃ (A : D.Dynamics P ε) (g₁ g₂ : ℝ) (μc : ℝ → ℝ),
      0 < g₁ ∧ g₁ < g₂ ∧ ∀ g ∈ Ioo g₁ g₂,
        LinearSteps A g (μc g) K K₂ C B ∧ WickColumns A g (μc g) C B ∧
        ∃ F : Dynamics.Frame A g (μc g) C B, F.Context U ∧ Frame.MobileLaws A g (μc g) ∧ Frame.MobileFloor A g (μc g) ∧ R A g (μc g)

theorem PointFamily.spectral {R : OrbitConditions D N} (h : PointFamily D P K K₂ J)
    (hp : D.Prepared P R) : SpectralFamily D P K K₂ J R := by
  obtain ⟨U,C,hC,B,hB,e,he,h⟩ := h
  obtain ⟨e',he',h'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hp
  refine ⟨U,C,hC,B,hB,min e e',lt_min he he',fun ε hε => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,A,g₁,g₂,μc,hg,hg',ha⟩ :=
    h ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩
  have ht := h' (show ε ∈ Ioc 0 e' from ⟨hε.1,hε.2.trans (min_le_right _ _)⟩)
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,A,g₁,g₂,μc,hg,hg',fun g hb => ?_⟩
  obtain ⟨ops,cols,F,ctx⟩ := ha g hb
  exact ⟨ops,cols,F,ctx,ht A g _ F.critical (hg.trans hb.1)⟩

def SpectralPlans (D : DCutoff) (N : NoiseBasis ρ) (K K₂ : ℝ) (R : OrbitConditions D N) : Prop :=
  ∃ κ κ' c A G Gh : ℝ, ∀ᶠ L : ℕ in atTop, Odd L →
    ∃ P : Plan N, P.L = L ∧ P.κ = κ ∧ P.κ' = κ' ∧ P.c = c ∧ P.A = A ∧ P.G = G ∧ P.Gh = Gh ∧
      P.sourceAt ∧ P.atWeight (10+1) ∧ P.atWeight (10+5) ∧ P.K₀ = K ∧
      P.doubleAt (10+4) K₂ ∧ P.atWeight 10 ∧ P.atWeight (10+4) ∧ D.Compared P ∧ Prepared D P R

theorem spectral_of_plans {R : OrbitConditions D N} (hD : D.Uniform N) (hk : 0 < K) (hk₂ : 0 < K₂)
    (hp : D.SpectralPlans N K K₂ R) :
    ∃ J > (0:ℝ), ∃ κ κ' c A G Gh : ℝ, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ P.κ = κ ∧ P.κ' = κ' ∧ P.c = c ∧ P.A = A ∧ P.G = G ∧ P.Gh = Gh ∧
        LocalSteps D P K K₂ J ∧ Wide P ∧ LargeScalar P ∧ MarkInput D P J ∧
          Frame.margin P ∧ PointWide P ∧ SpectralFamily D P K K₂ J R := by
  obtain ⟨κ,κ',c,A,G,Gh,hp⟩ := hp
  let J := projectionPrice G K
  let W := 5000 * (1 + (1+N.K₁+3*N.K₁^2) * modePrice N.K₁ K)
  have hlim (v : ℝ) : ∀ᶠ L : ℕ in atTop, v < (L:ℝ)^Abstract.η :=
    ((tendsto_rpow_atTop (by norm_num [Abstract.η] : 0 < Abstract.η)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop _)
  have hl := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((4096:ℝ)^9))
  obtain ⟨l,hh⟩ := eventually_atTop.mp (hp.and (hl.and
    ((scope_large (modePrice N.K₁ K) (oddPrice c G K) (evenPrice c G K)).and
      ((hlim (2*J)).and (hlim (W*(2*J)))))))
  obtain ⟨l',hr⟩ := eventually_atTop.mp (wide_point_eventually K N)
  refine ⟨J,projectionPrice_pos G hk,κ,κ',c,A,G,Gh,max (max l l') 3,le_max_right _ _,fun L hL ho => ?_⟩
  obtain ⟨u,hu,hw,hs,hm⟩ := hh L ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
  obtain ⟨P,hP,hκ,hκ',hc,hA,hG,hGh,h₀,h₁,h₂,hK,h₃,h₄,h₅,hcmp,hpre⟩ := u ho
  have hbig : (4096:ℝ)^9 ≤ P.L := hP.symm ▸ hu
  have hp' := projection_estimate D hbig
  rw [hG,hK] at hp'
  have q : LocalSteps D P K K₂ J :=
    ⟨hbig,hK,by rw [hG],h₄,h₅,h₃,h₀,h₁,h₂,shift_estimate D hbig h₄ hk₂ h₃,hp'⟩
  have hW : Wide P := by unfold Wide; rw [hP,hK,hc,hG]; exact hw
  have hS : LargeScalar P := by unfold LargeScalar; rw [hP,hK,q.price]; exact hs
  have hM : Frame.margin P := by
    unfold Frame.margin Frame.inflation scalarPrice
    rw [hP,hK,q.price]; exact hm
  exact ⟨P,hP,hκ,hκ',hc,hA,hG,hGh,q,hW,hS,markInput q hk₂,hM,
    hr L ((le_max_right _ _).trans ((le_max_left _ _).trans hL)) P hP q.main,
    ((q.contact_family hk₂ hD hW hS hM hcmp).points hW hS).spectral hpre⟩

end
end ConformalPhi4.Flow.FC.DCutoff
