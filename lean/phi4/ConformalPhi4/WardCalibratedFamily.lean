import ConformalPhi4.WardProbeComparison
import ConformalPhi4.WardMarkedFamily

/-! One common choice before the probe estimates, the block derivative and the two spectral readings. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling
set_option maxHeartbeats 1600000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {ε K K₂ J C B : ℝ} {A : D.Dynamics P ε} {g m : ℝ}
open Volume Dynamics

theorem sampleFamily_of_BMS (H : BMSEstimates) (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ), ∃ K > (0:ℝ), ∃ K₂ > (0:ℝ), ∃ J > (0:ℝ),
    ∃ κ κ' c A G Gh : ℝ, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ P.κ = κ ∧ P.κ' = κ' ∧ P.c = c ∧ P.A = A ∧ P.G = G ∧ P.Gh = Gh ∧
        LocalSteps D P K K₂ J ∧ Wide P ∧ LargeScalar P ∧ MarkInput D P J ∧
          Frame.margin P ∧ PointWide P ∧
            ∀ price, SampleFamily D P K K₂ J (ResponseReady D N) price := by
  obtain ⟨ρ,N,K,hK,K₂,h₂,J,hJ,κ,κ',c,a,G,Gh,L₀,hL,h⟩ := spectralFamily_of_BMS H hD
  refine ⟨ρ,N,K,hK,K₂,h₂,J,hJ,κ,κ',c,a,G,Gh,L₀,hL,fun L hl ho => ?_⟩
  obtain ⟨P,hP,h₁,h₂,h₃,h₄,h₅,h₆,t₁,t₂,t₃,t₄,t₅,t₆,S⟩ := h L hl ho
  refine ⟨P,hP,h₁,h₂,h₃,h₄,h₅,h₆,t₁,t₂,t₃,t₄,t₅,t₆,fun price =>
    S.samples hD ?_ price⟩
  intro e A g m hc hr
  exact Limit.probe_law hr.1 hr.2.1 hr.2.2.1 hc

end
end ConformalPhi4.Flow.FC.DCutoff

open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling
set_option maxHeartbeats 1600000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {ε K K₂ J C B : ℝ} {A : D.Dynamics P ε} {g m : ℝ}
open Volume Dynamics

theorem bulkFamily_of_BMS (H : BMSEstimates) (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ), ∃ K > (0:ℝ), ∃ K₂ > (0:ℝ), ∃ J > (0:ℝ),
    ∃ κ κ' c A G Gh : ℝ, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ P.κ = κ ∧ P.κ' = κ' ∧ P.c = c ∧ P.A = A ∧ P.G = G ∧ P.Gh = Gh ∧
        LocalSteps D P K K₂ J ∧ Wide P ∧ LargeScalar P ∧ MarkInput D P J ∧
          Frame.margin P ∧ PointWide P ∧
            ∀ price, BulkFamily D P K K₂ J (ResponseReady D N) price := by
  obtain ⟨ρ,N,K,hK,K₂,h₂,J,hJ,κ,κ',c,a,G,Gh,L₀,hL,h⟩ := sampleFamily_of_BMS H hD
  refine ⟨ρ,N,K,hK,K₂,h₂,J,hJ,κ,κ',c,a,G,Gh,L₀,hL,fun L hl ho => ?_⟩
  obtain ⟨P,hP,h₁,h₂,h₃,h₄,h₅,h₆,t₁,t₂,t₃,t₄,t₅,t₆,S⟩ := h L hl ho
  refine ⟨P,hP,h₁,h₂,h₃,h₄,h₅,h₆,t₁,t₂,t₃,t₄,t₅,t₆,fun price =>
    (S price).with_bulk ?_⟩
  intro e c' b' U V g m F ctx hr
  intro f hf x r hx n l u v c₀
  have hx' : Limit.Encloses (Initial.boxAt x r) f := hx
  exact Limit.reading_linear hr.1 hr.2.1 hr.2.2.1 hf hx' ctx n l u v c₀

end
end ConformalPhi4.Flow.FC.DCutoff

open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical BMS
open Dynamics FSp
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {f : Test} {n l r : ℕ}
open Dynamics.Frame
variable {C B : ℝ} {U : PairPlan P} {F : Dynamics.Frame A g m C B}
    (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL)
    (hs : SingleFormula D P ε) (hi : InsertionFormula D P ε) (hg : 0 < g)
    {γ : ℕ → Measure Sm} (law : ∀ q, D.Gaussian (scalingDimension ε) P.L (n+l) q (γ q))
    (ctx : F.Context U) (h₆ : SixAt A g m)

include room rt he hs hi hg law ctx h₆ in
theorem point_integral_eq (hf : HasCompactSupport f) (q : Track F 0 false)
    (hq : (q.v 0).val.val = defectMark A g m) :
    pointIntegral A g m q.v n l f =
      ∫ x, defectPoint D ((P.L:ℝ)^n) (actual D (scalingDimension ε) g m P.L n l γ f) x := by
  let b := chooseBox f hf
  have heq := defect_projected room rt he hs hi hg law ctx (h₆ n l _ law f hf)
    (h₆ n l _ law 0 HasCompactSupport.zero) b.bounded b.radius q hq
  have hP := zero_lt_one.trans P.L1
  rw [pointIntegral,dif_pos hf,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [heq x,mul_div_cancel₀ _ (by positivity)]

include room rt he hs hi hg ctx h₆ in
theorem integrated_iff (floor : MobileFloor A g m) (lin : LinearRead A g m)
    (q : Track F 0 false) (hq : (q.v 0).val.val = defectMark A g m)
    (γ' : ℕ → ℕ → ℕ → Measure Sm)
    (hγ' : ∀ n l j, D.Gaussian (scalingDimension ε) P.L (n+l) j (γ' n l j)) :
    Integrated F q ↔ ∀ (f : Test), HasCompactSupport f → ∀ n l,
      F.canonicalJ n l f =
        ∫ x, defectPoint D ((P.L:ℝ)^n) (actual D (scalingDimension ε) g m P.L n l (γ' n l) f) x := by
  rw [ctx.integrated_iff floor lin q]
  have eq (f : Test) (hf : HasCompactSupport f) (n l : ℕ) :=
    point_integral_eq room rt he hs hi hg (hγ' n l) ctx h₆ hf q hq
  exact ⟨fun h f hf n l => (h f hf n l).trans (eq f hf n l),
    fun h f hf n l => (h f hf n l).trans (eq f hf n l).symm⟩

end
end ConformalPhi4.Limit

open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling
set_option maxHeartbeats 1600000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {ε K K₂ J C B : ℝ} {A : D.Dynamics P ε} {g m : ℝ}
open Volume Dynamics

theorem calibratedFamily_of_BMS (H : BMSEstimates) (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ), ∃ K > (0:ℝ), ∃ K₂ > (0:ℝ), ∃ J > (0:ℝ),
    ∃ κ κ' c A G Gh : ℝ, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ P.κ = κ ∧ P.κ' = κ' ∧ P.c = c ∧ P.A = A ∧ P.G = G ∧ P.Gh = Gh ∧
        LocalSteps D P K K₂ J ∧ Wide P ∧ LargeScalar P ∧ MarkInput D P J ∧
          Frame.margin P ∧ PointWide P ∧
            MarkedFamily D P K K₂ J (ResponseReady D N) := by
  obtain ⟨ρ,N,K,hK,K₂,h₂,J,hJ,κ,κ',c,a,G,Gh,L₀,hL,h⟩ := bulkFamily_of_BMS H hD
  refine ⟨ρ,N,K,hK,K₂,h₂,J,hJ,κ,κ',c,a,G,Gh,L₀,hL,fun L hl ho => ?_⟩
  obtain ⟨P,hP,h₁,h₂,h₃,h₄,h₅,h₆,t₁,t₂,t₃,t₄,t₅,t₆,S⟩ := h L hl ho
  refine ⟨P,hP,h₁,h₂,h₃,h₄,h₅,h₆,t₁,t₂,t₃,t₄,t₅,t₆,(S (Frame.chartPrice D)).marked⟩

end
end ConformalPhi4.Flow.FC.DCutoff
