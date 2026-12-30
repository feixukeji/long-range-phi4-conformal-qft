import ConformalPhi4.WardProbeInterpolation

/-! Reduction of all three fixed-depth samples to the unweighted
comparison. The uniform response error is used only once. -/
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
variable {F} (G : Context F U) {j : E3 → ℝ} {X Y : Finset Blk}
  {w : Family A} {a d : ℝ}
  (hw : Volume.Input A (2*P.κ) X w) (hp : Located X j) (ht : mass j ≤ T)
  (hv : RealData (values w)) (ha : 0 ≤ a)
open Abstract (WickProbe Sample Column)
variable (hD : MobileFloor A g m) (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ))
  (hT : mass (f ∘ euclid) ≤ T)
  {E : ℝ} (hE : 0 ≤ E) (he : F.halfError r f hf.compact E)

def probeScale (D : DCutoff) (U : PairPlan P) (C R M T E : ℝ) (r : ℕ) :=
  wickScale P E (responsePrice D U C R M T r * wickCap P) R

lemma probeScale_big (D : DCutoff) (U : PairPlan P) (C R M T E : ℝ) (r : ℕ) :
    1 < probeScale D U C R M T E r := wickScale_big _ _ _ _

include G hD hf hr hT hE he in
theorem Context.wick_probe :
    WickProbe ε (probeScale D U C R M T E r) (missing A) (probeMean A f)
      (F.wickAt r f hf.compact) := by
  have hp := responsePrice_pos D U G.cp R hf.2.1 T r
  have hc := readPrice_pos P .linear
  have hZ : 0 ≤ responsePrice D U C R M T r * wickCap P :=
    mul_nonneg hp.le ((mul_nonneg zero_le_two hc.le).trans (wickCap_le P .linear))
  have h (j : Wick.Power) (n : ℕ) (x : R3) :=
    weight_half (P := P) hE hZ A.S.small.range.1
      (A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)) (norm_nonneg x)
      (he j n x) (R := R) (fun hx => by
        rw [probe_support A hf.1 n hx,show (column j).gaussian (missing A) 0 = 0 by
          cases j <;> simp [column,Column.gaussian],sub_zero]
        have ht := G.wick_spatial hD hf hr hT j n x
        rw [reach_exp] at ht
        exact ht.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (wickCap_le P j) hp.le) (Real.exp_pos _).le))
  exact ⟨h .linear,h .square,h .fourth⟩

def Context.probe_sample (G : Context F U) (hD : MobileFloor A g m)
    {s E Q : ℝ} (h : Probe D P f R M a) (hr : R+2 ≤ (r:ℝ))
    (hT : mass (f ∘ euclid) ≤ T) (hE : 0 ≤ E) (he : F.halfError r f h.test.compact E)
    (hs : 0 < s) (j : Column) (Z : ℕ → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (F.wickAt r f h.test.compact j.index n) volume)
    (hi : ∀ n, |Z n - s * ∫ x, j.weight (probeMean A f n x) * F.wickAt r f h.test.compact j.index n x|
      ≤ Q * ε^(1/2:ℝ))
    (hp : ProbeRoom P D M (probeScale D U C R M T E r) s a K Q ε) :
    Sample j ε Z (s*a/2 + K*ε^(1/3:ℝ)) :=
  h.sample (probeScale_big ..) hs (G.wick_probe hD h.test hr hT hE he) j Z hm hi hp

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
