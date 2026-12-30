import ConformalPhi4.WardResponseFamily
import ConformalPhi4.Limit.Shared

/-! Combine the periodic comparison and the marked estimates before choosing
the open interval. The limit law works on every positive critical orbit. -/
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g μ J B C : ℝ} {A : D.Dynamics P ε}
  {U : PairPlan P} {F : Dynamics.Frame A g μ C B} {ν : Law} {p : Test}

lemma LimitData.dil (d : LimitData A g μ ν) (p : Test) (hp : HasCompactSupport p) :
    CutEstimate A g μ d.gaussian (fun _ => 1) p (dilW d.vol (scalingDimension ε) p) := by
  obtain ⟨w,h,_⟩ := (d.ward p hp).dilation
  exact ⟨w,h⟩

lemma LimitData.spec (d : LimitData A g μ ν) (b : R3) (p : Test) (hp : HasCompactSupport p) :
    CutEstimate A g μ d.gaussian (fun x => 2 * ⟪b,x⟫) p
      (specialW d.vol (scalingDimension ε) b p) := by
  obtain ⟨w,h,_⟩ := (d.ward p hp).special b
  exact ⟨w,h⟩

theorem LimitData.ward_of_bulk (d : LimitData A g μ ν)
    (ready : ResponseReady D N A g μ) (hg : 0 < g) (ctx : F.Context U)
    (floor : Frame.MobileFloor A g μ) (lin : Frame.LinearRead A g μ)
    (identity : BlockIdentity F d.gaussian) (mass : MassCalibration ctx floor lin)
    {hp : HasCompactSupport p} (h : F.Calibrated p hp) :
    DScale (scalingDimension ε) ν ∧ DExpWard (scalingDimension ε) ν :=
  ward_of_readings ready hg ctx floor lin d.law d.witness d.first d.dil d.spec
    identity mass h d.moments

def CommonData (A : D.Dynamics P ε) :=
  ∃ ν : Law, IsProbabilityMeasure ν ∧ Abstract.HasExp ν ∧
    ∀ g μ, A.Critical g μ → 0 < g → Nonempty (LimitData A g μ ν)

theorem Input.commonData (h : Input D P) (hm : MarkInput D P J) (hJ : 0 ≤ J)
    (hl : 513*J < (P.L:ℝ)^Abstract.η) (hw : P.atWeight 10) (hw' : P.atWeight (10+4))
    (b₁ : Boosted P 27) (b₂ : Boosted P 81) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ A : D.Dynamics P ε, CommonData A := by
  filter_upwards [h.proposition41 hm hJ hl hw hw', h.single,
    h.proposition61 hm hJ hl hw hw' b₁ b₂] with ε hj hs hw
  intro A
  obtain ⟨Z,hb,hz,_⟩ := hj A
  obtain ⟨ν,hp,he,hv,hi⟩ := hz.common hb hs
  have hν : FamilyLimit A (Abstract.lap ν) := fun f hf => by rw [hv f hf]; exact hz f hf
  refine ⟨ν,hp,he,fun g μ hc hg => ?_⟩
  obtain ⟨u,z,hu,hz,_,hz'⟩ := hi g μ hc hg
  choose Γ hΓ using fun n m q => D.exists_gaussian (scalingDimension ε) P.odd.pos (n+m) q
  exact ⟨⟨u,z,Γ,hΓ,hu,hz,hν.moments hb hs hc hg hu hz hp hz',
    hw A g μ hc hg Γ hΓ u hu z hz⟩⟩

end
end ConformalPhi4.Limit

namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling Volume Dynamics
set_option maxHeartbeats 2200000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {K K₂ J : ℝ}

def JointReady (D : DCutoff) (N : NoiseBasis ρ) : OrbitConditions D N :=
  fun {P _} A g μ => ResponseReady D N A g μ ∧ Boosted P 27 ∧ Boosted P 81 ∧
    Limit.CommonData A

theorem jointPlans_of_BMS (H : BMSEstimates) (D : DCutoff) (N : NoiseBasis ρ) :
    ∃ K > 0, ∃ K₂ > 0, D.SpectralPlans N K K₂ (JointReady D N) := by
  obtain ⟨K,hK,K₂,h₂,_,_,κ,κ',c,A,G,Gh,h⟩ := shared_plans 10 H N
  let J := projectionPrice G K
  have hlarge : ∀ᶠ L : ℕ in atTop, 513*J < (L:ℝ)^Abstract.η :=
    ((tendsto_rpow_atTop (by norm_num [Abstract.η] : 0 < Abstract.η)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop _)
  have hwide : ∀ᶠ L : ℕ in atTop, (4096:ℝ)^9 ≤ L :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  refine ⟨K,hK,K₂,h₂,κ,κ',c,A,G,Gh,?_⟩
  filter_upwards [h,hlarge,hwide] with L hL hl hw ho
  obtain ⟨P,hP,hκ,hκ',hc,hA,hG,hGh,hs,h₁₁,h₁₅,h₀,hd,h₁₀,h₁₄,b₁,b₂,hi,_⟩ := hL ho
  rw [← hP] at hl hw
  have hproj := projection_estimate D hw
  rw [hG,h₀] at hproj
  have q : LocalSteps D P K K₂ J :=
    ⟨hw,h₀,by rw [hG],h₁₀,h₁₄,hd,hs,h₁₁,h₁₅,shift_estimate D hw h₁₀ h₂ hd,hproj⟩
  refine ⟨P,hP,hκ,hκ',hc,hA,hG,hGh,hs,h₁₁,h₁₅,h₀,hd,h₁₀,h₁₄,
    compared_of_boosted D b₁ b₂,?_⟩
  have he := (hi D).commonData (markInput q h₂) (projectionPrice_pos G hK).le hl h₁₀ h₁₄ b₁ b₂
  filter_upwards [prepared_of_boosted D b₁ b₂,he] with ε hr he
  intro a g μ hcrit hg
  obtain ⟨hm,hf,hready⟩ := hr a g μ hcrit hg
  exact ⟨hm,hf,hready,b₁,b₂,he a⟩

theorem SpectralFamily.joint (h : SpectralFamily D P K K₂ J (JointReady D N))
    (hD : ∃ x, D.g x ≠ 0) :
    MarkedFamily D P K K₂ J (JointReady D N) := by
  have S := h.samples hD (fun _ _ _ hc hr =>
    Limit.probe_law hr.1.1 hr.1.2.1 hr.1.2.2.1 hc) (Frame.chartPrice D)
  refine (S.with_bulk ?_).marked
  intro e c b U a g μ F ctx hr f hf x r hx n l u v c₀
  have hx' : Limit.Encloses (Initial.boxAt x r) f := hx
  exact Limit.reading_linear hr.1.1 hr.1.2.1 hr.1.2.2.1 hf hx' ctx n l u v c₀

theorem jointFamily_of_BMS (H : BMSEstimates) (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ), ∃ K > (0:ℝ), ∃ K₂ > (0:ℝ), ∃ J > (0:ℝ),
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ LocalSteps D P K K₂ J ∧ Wide P ∧ LargeScalar P ∧
        MarkInput D P J ∧ Frame.margin P ∧ PointWide P ∧
        MarkedFamily D P K K₂ J (JointReady D N) := by
  obtain ⟨ρ,N,hu⟩ := uniform hD
  obtain ⟨K,hK,K₂,h₂,hp⟩ := jointPlans_of_BMS H D N
  obtain ⟨J,hJ,_,_,_,_,_,_,L₀,hL,h⟩ := spectral_of_plans hu hK h₂ hp
  refine ⟨ρ,N,K,hK,K₂,h₂,J,hJ,L₀,hL,fun L hl ho => ?_⟩
  obtain ⟨P,hP,_,_,_,_,_,_,q,w,s,hm,hm',hw,hf⟩ := h L hl ho
  exact ⟨P,hP,q,w,s,hm,hm',hw,hf.joint hD⟩

end
end ConformalPhi4.Flow.FC.DCutoff
