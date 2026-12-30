import ConformalPhi4.WardOddIdentity

/-! Both calibrated spectral readings for every Gaussian realization
on the same trajectory. J here is the spatial integral. -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Ward1 (BC Gf Jf KK XX V1 v1)
set_option maxHeartbeats 1500000
variable {D : DCutoff} {Δ g μ c : ℝ} {L n m q M : ℕ}
  {C : Sm} {j χ : E3 → ℝ} {γ : Measure Sm} {f : Test}
variable {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N}
  {ε : ℝ} {A : D.Dynamics P ε} {B C' : ℝ} {U : PairPlan P}
  {F : Dynamics.Frame A g μ C' B}
open Dynamics BMS
open Dynamics.Initial (probeMean)

open Dynamics.Frame FSp

def spatialField (A : D.Dynamics P ε) (g μ : ℝ) (Γ : ℕ → ℕ → ℕ → Measure Sm)
    (f : Test) (n l : ℕ) :=
  defectPoint D ((P.L:ℝ)^n) (actual D (scalingDimension ε) g μ P.L n l (Γ n l) f)

def slopeField (A : D.Dynamics P ε) (g μ : ℝ) (Γ : ℕ → ℕ → ℕ → Measure Sm)
    (f : Test) (n l : ℕ) (x : R3) :=
  (actual D (scalingDimension ε) g μ P.L n l (Γ n l) f).V (barePoint ((P.L:ℝ)^n) x)

variable (ready : ResponseReady D N A g μ) (hg : 0 < g) (ctx : F.Context U)
    {Γ : ℕ → ℕ → ℕ → Measure Sm} (law : ∀ n l q, D.Gaussian (scalingDimension ε) P.L (n+l) q (Γ n l q))

include ready law in
lemma spatial_measurable (hf : HasCompactSupport f) (n l : ℕ) :
    AEStronglyMeasurable (spatialField A g μ Γ f n l) volume := by
  have h₆ : SixAt A g μ := ready.2.2.2.2.2
  have hp (q) := (law n l q).1
  have h : RegularFields (actual D (scalingDimension ε) g μ P.L n l (Γ n l) f) :=
    fields_regular (h₆ n l _ (law n l) f hf) (h₆ n l _ (law n l) 0 HasCompactSupport.zero)
      (weightAt_meas D _ _ _ P.odd.pos n l hf)
      (weightAt_meas D _ _ _ P.odd.pos n l HasCompactSupport.zero) _ _ _ _
  let r := actual D (scalingDimension ε) g μ P.L n l (Γ n l) f
  have hm : Measurable fun p : E3 × E3 => D.u (euclid (p.1-p.2)) * r.Q p :=
    (D.u_cont.measurable.comp (euclid.continuous.measurable.comp
      (measurable_fst.sub measurable_snd))).mul h.pair.1
  have hu : Measurable (defect D r) := h.act.1.add
    ((hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.const_mul _)
  have hb : Continuous (barePoint ((P.L:ℝ)^n)) := (continuous_const_smul _).comp euclid.symm.continuous
  exact ((hu.comp hb.measurable).const_mul _).aestronglyMeasurable

def PhysicalReadings (F : Dynamics.Frame A g μ C' B) (f : Test) : Prop :=
  letI := A.centerAdd 1
  letI := A.centerScalar 1
  letI := A.centerAdd (-1)
  letI := A.centerScalar (-1)
  ∃ q : Track F 0 false, (q.v 0).val.val = defectMark A g μ ∧
  ∃ u : Abstract.EvenInput (A.Center 1 × ℝ × ℝ × A.Center 1) P.L (scalingDimension ε) ε (pointIntegral A g μ q.v),
  ∃ o : Abstract.OddInput (A.Center (-1) × ℝ × A.Center (-1)) P.L (scalingDimension ε) ε,
  u.f₁ = f ∧ ∀ (Γ : ℕ → ℕ → ℕ → Measure Sm),
    (∀ n l j, D.Gaussian (scalingDimension ε) P.L (n+l) j (Γ n l j)) →
    ∀ (p : Test), HasCompactSupport p →
      (∀ n l, AEStronglyMeasurable (spatialField A g μ Γ p n l) volume) ∧
      (∀ n l, pointIntegral A g μ q.v n l p = ∫ x, spatialField A g μ Γ p n l x) ∧
      Abstract.Runs P.L (scalingDimension ε) false u.envelope
        (fun n l x => spatialField A g μ Γ p n l x / ((P.L:ℝ)^3)^n) ∧
      Abstract.Runs P.L (scalingDimension ε) true o.orbit (slopeField A g μ Γ p)

include ready hg ctx in
theorem physical_readings {hf : HasCompactSupport f} (h : F.Calibrated f hf) :
    PhysicalReadings F f := by
  let := A.centerAdd 1
  let := A.centerScalar 1
  let := A.centerAdd (-1)
  let := A.centerScalar (-1)
  obtain ⟨⟨q,hq,u,hu,he⟩,h₁⟩ := h
  obtain ⟨o,w,hw,ho⟩ := h₁ (odd_ibp ready hg ctx hf)
  refine ⟨q,hq,u,o,hu,fun Γ hΓ p hp => ⟨spatial_measurable ready hΓ hp,?_,?_,?_⟩⟩
  · obtain ⟨room,rt,hc,hs,hi,h₆⟩ := ready
    exact fun n l => point_integral_eq room rt hc hs hi hg (hΓ n l) ctx h₆ hp q hq
  · obtain ⟨room,rt,hc,hs,hi,h₆⟩ := ready
    let b := chooseBox p hp
    have h₂ := he p hp
    have eq := funext fun n => funext fun l => funext fun x =>
      defect_projected room rt hc hs hi hg (hΓ n l) ctx (h₆ n l _ (hΓ n l) p hp)
        (h₆ n l _ (hΓ n l) 0 HasCompactSupport.zero) b.bounded b.radius q hq x
    rw [eq] at h₂
    exact h₂
  · obtain ⟨room,rt,hc,hs,hi,_⟩ := ready
    let b := chooseBox p hp
    have h₂ := ho p hp
    have eq := funext fun n => funext fun l => funext fun x =>
      slope_at room rt hc F.critical hs hi hg (hΓ n l) ctx b.bounded b.radius w hw x
    rw [eq] at h₂
    exact h₂

end
end ConformalPhi4.Limit
