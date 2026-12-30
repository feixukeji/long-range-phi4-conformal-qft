import ConformalPhi4.WardPhysicalDecay
import ConformalPhi4.Abstract.Limit

/-! Boundary of the marked-activity argument. The cost of the cutoff
identity is supplied by the endpoint calculation. The other two inputs
are the comparison of the two integrated responses and the mass test. -/
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Dynamics Dynamics.Frame BMS Dichotomy
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g μ B C : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
  {F : Dynamics.Frame A g μ C B} {f : Test} {Γ : ℕ → ℕ → ℕ → Measure Sm}
  {u : ℕ → ℕ → ℕ → Law} {z : ℕ → ℕ → Law} {ν : Law}

def BlockIdentity (F : Dynamics.Frame A g μ C B) (Γ : ℕ → ℕ → ℕ → Measure Sm) : Prop :=
  ∀ p : Test, HasCompactSupport p → ∀ n l, F.canonicalJ n l p =
    ∫ x, spatialField A g μ Γ p n l x

def MassCalibration (ctx : F.Context U) (floor : MobileFloor A g μ) (lin : LinearRead A g μ) : Prop :=
  ∃ p : Test, ∃ hp : HasCompactSupport p, ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧
    Abstract.Reading .quadratic ε (fun n => -(ctx.bulk floor lin).test hp 1 n (e A.Stable))
      (c+K*bulkDrift P ε) ∧
    ∀ n x, |(ctx.bulk floor lin).test hp 1 n (x-x.1 • e A.Stable)| ≤ K * A.S.rg.nonmass x

def CutEstimate (A : D.Dynamics P ε) (g μ : ℝ) (Γ : ℕ → ℕ → ℕ → Measure Sm)
    (σ : R3 → ℝ) (p : Test) (W : ℕ → ℕ → ℝ) : Prop :=
  ∃ a : Abstract.Cut P.L (scalingDimension ε) σ p D.u W
      (spatialField A g μ Γ p) (slopeField A g μ Γ p),
    ∃ K, Abstract.Budget K (Abstract.shell P.L (scalingDimension ε))
      (Abstract.rate P.L (scalingDimension ε)) ∧
      Abstract.Infrared K (Abstract.shell P.L (scalingDimension ε))
        (Abstract.rate P.L (scalingDimension ε)) P.L a.ir

def CutEstimate.ends {σ : R3 → ℝ} {p : Test} {W : ℕ → ℕ → ℝ} {orbit : ℕ → ℝ}
    (h : CutEstimate A g μ Γ σ p W)
    (odd : Abstract.Runs P.L (scalingDimension ε) true orbit (slopeField A g μ Γ p)) :
    Abstract.Ends P.L (scalingDimension ε) σ p W (spatialField A g μ Γ p) orbit where
  kernel := D.u
  integrable := kernel_integrable D
  range := fun x hx => D.u_support x hx.le
  V := slopeField A g μ Γ p
  odd := odd
  cut := h.choose
  ir := h.choose_spec

variable (ready : ResponseReady D N A g μ) (hg : 0 < g) (ctx : F.Context U)
  (floor : MobileFloor A g μ) (lin : LinearRead A g μ)
  (law : ∀ n l q, D.Gaussian (scalingDimension ε) P.L (n+l) q (Γ n l q))
  (cut : ∀ n l q, D.IsCut (scalingDimension ε) g μ P.L n l q (u n l q))
  (first : ∀ n l, IsProbabilityMeasure (z n l) ∧ WeakLim (u n l) atTop (z n l))
  (dil : ∀ p : Test, HasCompactSupport p →
    CutEstimate A g μ Γ (fun _ => 1) p (dilW z (scalingDimension ε) p))
  (spec : ∀ b (p : Test), HasCompactSupport p →
    CutEstimate A g μ Γ (fun x => 2 * ⟪b,x⟫) p (specialW z (scalingDimension ε) b p))
  (identity : BlockIdentity F Γ) (mass : MassCalibration ctx floor lin)
  {hf : HasCompactSupport f} (h : F.Calibrated f hf)

include ready hg ctx floor lin law cut first dil spec identity mass h

theorem physical_input :
    letI := A.centerAdd 1
    letI := A.centerScalar 1
    letI := A.centerAdd (-1)
    letI := A.centerScalar (-1)
    ∃ w : Abstract.WardInput (A.Center (-1) × ℝ × A.Center (-1))
        (A.Center 1 × ℝ × ℝ × A.Center 1) A.Stable P.L (scalingDimension ε) ε,
      w.dilW = dilW z (scalingDimension ε) ∧ w.specialW = specialW z (scalingDimension ε) ∧
      w.point = spatialField A g μ Γ := by
  let := A.centerAdd 1
  let := A.centerScalar 1
  let := A.centerAdd (-1)
  let := A.centerScalar (-1)
  obtain ⟨q,hq,v,o,_,read⟩ := physical_readings ready hg ctx h
  obtain ⟨p,hp,hcal⟩ := mass
  have hq' : Integrated F q := (ctx.integrated_iff floor lin q).mpr fun t ht n l =>
    (identity t ht n l).trans ((read Γ law t ht).2.1 n l).symm
  have hs : SingleFormula D P ε := ready.2.2.2.1
  refine ⟨{ J := pointIntegral A g μ q.v
            ρ := bulkRate P
            err := bulkError P ε
            bulk := ctx.pointBulk floor lin q hq'
            mass := ctx.pointMass floor lin q hq' p hp hcal
            odd := o
            even := v
            point := spatialField A g μ Γ
            measurable := fun t ht => (read Γ law t ht).1
            integral := fun t ht => (read Γ law t ht).2.1
            centered := fun t ht => (read Γ law t ht).2.2.1
            dilW := dilW z (scalingDimension ε)
            bounded := ?_
            dilation := fun t ht => (dil t ht).ends (read Γ law t ht).2.2.2
            specialW := specialW z (scalingDimension ε)
            special := fun b t ht => (spec b t ht).ends (read Γ law t ht).2.2.2 },
          rfl,rfl,rfl⟩
  exact one_response_bound hs hg ctx cut first hp (direction_compact (scalingDimension ε) 1 0 hp)

theorem ward_of_readings (mom : MomentLimit z ν) :
    DScale (scalingDimension ε) ν ∧ DExpWard (scalingDimension ε) ν := by
  let := A.centerAdd 1
  let := A.centerScalar 1
  let := A.centerAdd (-1)
  let := A.centerScalar (-1)
  obtain ⟨w,hd,hs,_⟩ := physical_input ready hg ctx floor lin law cut first dil spec identity mass h
  have := mom.prob
  exact w.ward (trajectory_range A) (mom.convergence w hd hs)

end
end ConformalPhi4.Limit
