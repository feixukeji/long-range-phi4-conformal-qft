import ConformalPhi4.Point.ProbeBound

/-! §7 引理 amplitude 的中心块情形。把真实场插入用与奇扇区
相同的线性探针读取，应用谱分解，得到无逐步损失的标度指数。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics FSp
open Dynamics.Frame Dichotomy
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B R M a : ℝ} {A : D.Dynamics P ε} {f : Test} {ν : Law}
  {F : Dynamics.Frame A g m C B} {U : PairPlan P} {r : ℕ}

def CenterAmplitude (A : D.Dynamics P ε) (g m : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ∃ w : A.V Δ₀,
    w.val = Initial.propagate A g m 0 0 (wickData A g m 0 Δ₀ 0 .linear) n ∧
    Anchored.size w ≤ K * ((P.L:ℝ)^(-scalingDimension ε))^n

lemma oddIt_zero (F : Dynamics.Frame A g m C B) :
    letI := A.centerAdd (-1)
    letI := A.centerScalar (-1)
    ∀ (n : ℕ) (z : ℝ × A.Center (-1)), F.oddIt 0 n z = it F.odd n z := by
  let := A.centerAdd (-1)
  let := A.centerScalar (-1)
  intro n z
  simp [oddIt]

lemma odd_start (F : Dynamics.Frame A g m C B) (n : ℕ) :
    ((F.oddTrack 0 (1,0)).v n).val.val =
      Initial.propagate A g m 0 0 (wickData A g m 0 Δ₀ 0 .linear) n := by
  rw [Track.odd_image]
  have he : ((F.oddTrack 0 (1,0)).v 0).val.val = wickData A g m 0 Δ₀ 0 .linear := by
    change (F.readOdd 0 (1,0)).val = _
    simp only [readOdd_apply,one_smul,Submodule.coe_zero,add_zero]
    exact (F.vector 0 .linear).eq
  rw [he]

theorem center_amplitude (ready : ResponseReady D N A g m) (hg : 0 < g)
    (ctx : F.Context U) (d : LimitData A g m ν) (floor : MobileFloor A g m)
    (lin : LinearRead A g m) (law : ProbeLaw A g m)
    (p : Initial.Probe D P f R M a) (hr : R+2 ≤ (r:ℝ))
    (samples : F.Samples r f p.test.compact a (chartPrice D U C f))
    (gaps : Gaps P C B ε) : CenterAmplitude A g m := by
  let := A.centerAdd (-1)
  let := A.centerScalar (-1)
  let X := A.Center (-1)
  let Z := ℝ × A.Center (-1)
  let v : Z := (1,0)
  let w := (F.oddTrack 0 v).v
  let L := ctx.oddProbe floor lin law f p.test.compact
  obtain ⟨K,hK,h⟩ := probe_orbit_bound ready hg ctx d p.test.compact w (odd_start F)
  have he (i : ℕ) : (w i).val = F.readOdd i (it F.odd i v) := by
    change F.readOdd (0+i) (F.oddIt 0 i v) = _
    rw [Nat.zero_add,oddIt_zero F]
  have hF (i : ℕ) : |L i (it F.odd i v)| ≤ K * (Wick.rate P.L ε .linear)^i := by
    rw [(rates P ε).1]
    unfold L
    rw [ctx.odd_evaluation floor lin law i p.test.compact w _ (he i)]
    exact h i
  obtain ⟨D₀,c,hD,hc,hl,hm⟩ := ctx.odd_calibration floor lin law p.test hr p.pos samples
    (LinearMap.id : Z →ₗ[ℝ] Z) (fun _ => le_rfl) rfl
  have htest (i : ℕ) : c + D₀ * ε^(1/3:ℝ) ≤ |L i (e X)| := hm.lower i
  have hl' (i : ℕ) (z : Z) : |L i z| ≤ D₀ * ‖z‖ := hl i z
  have gap := gaps.1
  have hq : columnPrice P C B .linear * ε + oddLoss P B ε ≤ Wick.rate P.L ε .linear := by
    nlinarith only [gap.fast,gap.tiny,gap.small,gap.pos]
  let J := (K + D₀ * ‖v.2‖) / c + ‖v.2‖
  have hj : 0 ≤ J := by unfold J; positivity
  have ht (i : ℕ) : ‖it F.odd i v‖ ≤ J * (Wick.rate P.L ε .linear)^i :=
    F.odd_columns.step.controlled gap L hD hc hl' htest v hq hF i
  have hu : 0 ≤ oddReadPrice P / ε^2 :=
    div_nonneg (add_nonneg (readPrice_pos P .linear).le zero_le_one) (sq_nonneg _)
  refine ⟨oddReadPrice P / ε^2 * J,mul_nonneg hu hj,fun i =>
    ⟨(w i).val,odd_start F i,?_⟩⟩
  have hy := (F.odd_track_cost 0 v i).1
  rw [oddIt_zero F] at hy
  refine hy.trans ((mul_le_mul_of_nonneg_left (ht i) hu).trans_eq ?_)
  rw [← mul_assoc,(rates P ε).1]; rfl

end
end ConformalPhi4.Limit
