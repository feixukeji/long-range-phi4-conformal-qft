import ConformalPhi4.WardEvenSample

/-! The odd chart reads the exact integrated response of V′. Its
remaining input is the bounded integration-by-parts identity in §6.2. -/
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

def OddIBP (A : D.Dynamics P ε) (g m : ℝ) (f : Test) (hf : HasCompactSupport f) : Prop :=
  ∀ w : ℕ → A.RealV, (∀ i, (w i).val.val =
      propagate A g m 0 0 (derivativeData A g m Δ₀ 0) i) →
    ∃ (a b : ℕ → ℝ) (B : ℝ), (∀ i, |a i| + |b i| ≤ B) ∧ ∀ i,
      a i = b i - ((P.L:ℝ)^(3-scalingDimension ε))^i *
        ∫ x, probeMean A f i x * atPoint A g m (chooseBox f hf).r f hf w i 1 x

include G floor lin law in
lemma Context.odd_evaluation (n : ℕ) (hf : HasCompactSupport f) (w : ℕ → A.RealV)
    (z : Z₁) (hw : (w n).val = F.readOdd n z) :
    G.oddProbe floor lin law f hf n z =
      ∫ x, probeMean A f n x * atPoint A g m (chooseBox f hf).r f hf w n 1 x := by
  have he : w n = F.oddLift n z := Subtype.ext hw
  unfold oddProbe
  rw [LinearMap.comp_apply]
  change (∫ x, scalarProbe A g m lin .odd (chooseBox f hf) n (F.oddLift n z) x) = _
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [atPoint,he,scalarProbe,Abstract.Column.weight]; rfl)

include G floor law lin p hr samples gaps laws reg in
theorem Context.calibrated_odd (hi : OddIBP A g m f p.test.compact) :
    letI := A.centerAdd (-1)
    letI := A.centerScalar (-1)
    ∃ u : Abstract.OddInput Y₁ P.L (scalingDimension ε) ε, ∃ w : ℕ → A.RealV,
      (∀ i, (w i).val.val = propagate A g m 0 0 (derivativeData A g m Δ₀ 0) i) ∧
      ∀ (f' : Test) (hf : HasCompactSupport f'),
        Abstract.Runs P.L (scalingDimension ε) true u.orbit
          (atPoint A g m (chooseBox f' hf).r f' hf w) := by
  letI := A.centerAdd (-1)
  letI := A.centerScalar (-1)
  obtain ⟨S,t,_,π,z,hS,w,hw,hv,hR⟩ := G.slope_runs laws reg floor
  have hb := G.odd_calibration floor lin law p.test hr p.pos samples π.drop π.cost π.lead
  obtain ⟨hg,_,_,hrem,_⟩ := gaps
  rw [(rates P ε).1] at hg hS
  let T := fun i => (G.oddProbe floor lin law f p.test.compact i).comp π.drop
  obtain ⟨a₁,b₁,c₁,h₁,h₂⟩ := hi w hw
  have he (i : ℕ) : a₁ i = b₁ i - ((P.L:ℝ)^(3-scalingDimension ε))^i *
      T i (it S i (π.start z)) := by
    rw [h₂]
    exact congrArg (fun r => b₁ i - ((P.L:ℝ)^(3-scalingDimension ε))^i * r)
      (G.odd_evaluation floor lin law i p.test.compact w _ (hv i)).symm
  let u : Abstract.OddInput Y₁ P.L (scalingDimension ε) ε :=
    { T := S
      v := π.start z
      d := oddLoss P B ε
      h := columnPrice P C B .linear * ε
      columns := hS
      gap := hg
      rem := hrem
      probe := T
      calibration := hb
      ibp := ⟨a₁,b₁,c₁,h₁,he⟩
      separation := (mass_rates A).2.2 }
  refine ⟨u,w,hw,fun f' hf => ?_⟩
  let b := chooseBox f' hf
  exact hR f' b.bounded b.r b.radius

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
