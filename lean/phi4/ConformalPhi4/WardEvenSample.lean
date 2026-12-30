import ConformalPhi4.WardProbeRates

/-! The full even input for the point integral on the autonomous
trajectory. The identification with the bulk integral is kept explicit. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
open MobileSource Dichotomy
variable {F} (G : Context F U) (floor : MobileFloor A g m)
variable (lin : LinearRead A g m) (law : ProbeLaw A g m)
  {a : ℝ} (p : Probe D P f R M a) (hr : R+2 ≤ (r:ℝ))
  (samples : F.Samples r f p.test.compact a (chartPrice D U C f))
  (gaps : Gaps P C B ε)
local notation "O" => A.Center (-1)
local notation "E" => A.Center 1
local notation "Z₁" => ℝ × O
local notation "Z₂" => ℝ × ℝ × E
local notation "Y₁" => O × Z₁
local notation "Y₂" => E × Z₂
variable (laws : MobileLaws A g m) (reg : RegionSmall P B ε)

def pointIntegral (A : D.Dynamics P ε) (g m : ℝ) (w : ℕ → A.RealV) (n l : ℕ) (f : Test) :=
  if hf : HasCompactSupport f then
    ((P.L:ℝ)^3)^n * ∫ x, atPoint A g m (chooseBox f hf).r f hf w n l x
  else 0

include G floor law lin in
lemma Context.even_evaluation (n : ℕ) (hf : HasCompactSupport f) (w : ℕ → A.RealV)
    (z : Z₂) (hw : (w n).val = F.readEven n z) :
    pointIntegral A g m w n 1 f =
      ((P.L:ℝ)^3)^n * G.evenProbe floor lin law f hf n z := by
  have he : w n = F.evenLift n z := Subtype.ext hw
  rw [pointIntegral,dif_pos hf]
  refine congrArg (_ * ·) ?_
  unfold evenProbe
  rw [LinearMap.comp_apply]
  change (∫ x, atPoint _ _ _ _ _ _ _ _ _ x) =
    ∫ x, scalarProbe A g m lin .quadratic (chooseBox f hf) n (F.evenLift n z) x
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [atPoint,he,scalarProbe,Abstract.Column.weight,one_mul]
  rfl

include G floor law lin p hr samples gaps laws reg in
theorem Context.calibrated_even :
    letI := A.centerAdd 1
    letI := A.centerScalar 1
    ∃ q : Track F 0 false, (q.v 0).val.val = defectMark A g m ∧
    ∃ u : Abstract.EvenInput Y₂ P.L (scalingDimension ε) ε (pointIntegral A g m q.v),
      u.f₁ = f ∧ ∀ (f' : Test) (hf : HasCompactSupport f'),
        Abstract.Runs P.L (scalingDimension ε) false u.envelope
          (atPoint A g m (chooseBox f' hf).r f' hf q.v) := by
  letI := A.centerAdd 1
  letI := A.centerScalar 1
  obtain ⟨S,t,_,π,z,h₄,hS,q,hq,hv,_,hR⟩ := G.defect_spectral laws reg floor
  have hb := G.even_calibration floor lin law p.test hr p.pos samples π.drop π.cost π.lead h₄
  obtain ⟨_,h₂,h₃,_,hr₀⟩ := gaps
  obtain ⟨_,e₂,e₄⟩ := rates P ε
  rw [e₂,e₄] at hS h₂
  rw [e₄] at h₃
  let T := fun i => (G.evenProbe floor lin law f p.test.compact (i+1)).comp π.drop
  have he (i : ℕ) : pointIntegral A g m q.v (i+1) 1 f =
      ((P.L:ℝ)^3)^(i+1) * T i (it S i (π.start z)) := by
    exact G.even_evaluation floor lin law (i+1) p.test.compact q.v _
      ((hv i).trans (by rw [Nat.add_comm 1 i]))
  let u : Abstract.EvenInput Y₂ P.L (scalingDimension ε) ε (pointIntegral A g m q.v) :=
    { T := S
      v := π.start z
      d := evenLoss P B ε
      h := evenHeight P C B * ε
      columns := hS
      gap₂ := h₂
      gap₄ := h₃
      rem := hr₀
      faster := (mass_rates A).1
      separation := (mass_rates A).2.1
      f₁ := f
      support := p.test.compact
      probe := T
      calibration := hb
      center := he }
  refine ⟨q,hq,u,rfl,fun f' hf => ?_⟩
  let b := chooseBox f' hf
  have henv : u.envelope = includeBare (fun j => ‖it S j (π.start z)‖) := by
    funext i; cases i <;> rfl
  rw [henv]
  exact hR f' b.bounded b.r b.radius

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
