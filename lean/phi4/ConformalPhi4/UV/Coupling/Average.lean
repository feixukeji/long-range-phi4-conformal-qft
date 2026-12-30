import ConformalPhi4.UV.Coupling.Weight
import ConformalPhi4.WardTraceFrame

/-! 把 B12 中实际使用的涨落平均的方向读数写成积分。
输入余项可逐层变化，常数只依赖方案、ε 和支集大小。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling JetN
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} (O : Orbit P ε) (J : O.S.rg.Shell) {X : Finset Blk}

local notation "V" => BMS.Field 6 (by decide) X

def remCost := P.A * O.S.gbar ^ (3/4-ηB)

lemma remCost_nn : 0 ≤ remCost O :=
  mul_nonneg P.Ap.le (Real.rpow_nonneg O.S.pos.le _)

lemma rem_bound (k : ℕ) (hx : IsPoly P.L 0 X) :
    fieldNorm O.S.rg.h P.κ ((O.x k).R X) ≤ ENNReal.ofReal (remCost O) :=
  (le_polymerNorm P.odd.pos le_rfl hx
    (fun Y => fieldNorm O.S.rg.h P.κ ((O.x k).R Y))).trans (O.adm k).activity

abbrev test (X : Finset Blk) := Spatial.one 6 (by decide) X

lemma test_bound (X : Finset Blk) :
    directionNorm 6 (by decide) X (test X) ≤ O.S.rg.h :=
  Spatial.one_bound.trans ((by norm_num : (1:ℝ) ≤ 30).trans O.S.width)

def sample (k : ℕ) (X : Finset Blk) (ζ : Sm) (s : ℝ) :=
  (O.x k).R X (restrictSmooth 6 O.S.rg.hσ X ζ + s • test X)

def jet (k : ℕ) (X : Finset Blk) (j : ℕ) (ζ : Sm) :=
  iteratedDeriv j (sample O k X ζ) 0

def readJet (k : ℕ) (X : Finset Blk) (j : ℕ) :=
  iteratedDeriv j (fun s : ℝ => averagedR J.M.P (restrictSmooth 6 O.S.rg.hσ X)
    ((O.x k).R X) (s • test X)) 0

lemma sample_meas (k : ℕ) (hx : IsPoly P.L 0 X) (s : ℝ) :
    Measurable fun ζ => sample O k X ζ s := by
  obtain ⟨F,hF⟩ := (O.adm k).regular X hx
  unfold sample; rw [← hF]
  exact F.shift_measurable _

lemma sample_smooth (k : ℕ) (hx : IsPoly P.L 0 X) (ζ : Sm) :
    ContDiff ℝ 9 (sample O k X ζ) := by
  obtain ⟨F,hF⟩ := (O.adm k).regular X hx
  unfold sample; rw [← hF]
  exact F.smooth.comp (contDiff_const.add (contDiff_id.smul contDiff_const))

lemma sample_bound (k : ℕ) (hx : IsPoly P.L 0 X) (ζ : Sm) (s : ℝ) :
    Jn 9 (sample O k X ζ) s ≤ remCost O *
      largeReg P.κ (restrictSmooth 6 O.S.rg.hσ X ζ + s • test X) := by
  obtain ⟨F,hF⟩ := (O.adm k).regular X hx
  have hb := rem_bound O k hx
  unfold sample
  rw [← hF] at hb ⊢
  exact F.line_bound O.hpos (remCost_nn O) hb _ _ (test_bound O X) _

lemma jet_meas (k : ℕ) (hx : IsPoly P.L 0 X) {j : ℕ} (hj : j ≤ 9) :
    Measurable (jet O k X j) :=
  meas_iter (sample_meas O k hx) (sample_smooth O k hx) j hj 0

lemma jet_bound (k : ℕ) (hx : IsPoly P.L 0 X) {j : ℕ} (hj : j ≤ 9) (ζ : Sm) :
    ‖jet O k X j ζ‖ ≤ j.factorial * remCost O * weight P X ζ := by
  have hb := sample_bound O k hx ζ 0
  rw [zero_smul,add_zero] at hb
  rw [mul_assoc]
  exact (norm_iter_le hj _ _).trans (mul_le_mul_of_nonneg_left hb (by positivity))

lemma weight_bound (hx : IsPoly P.L 0 X) : Integrable (weight P X) J.M.P ∧
    (∫ ζ, weight P X ζ ∂J.M.P) ≤ 2^X.card := by
  obtain ⟨hi,_,_,hb,_⟩ := (Bulk.estimate O J).regulator X 0 hx.2 0
  have hz : largeReg (2*P.κ) (0 : V) = 1 := by simp [largeReg,gradientEnergy]
  simp only [add_zero,hz,mul_one] at hi hb
  exact ⟨hi,hb⟩

lemma jet_int (k : ℕ) (hx : IsPoly P.L 0 X) {j : ℕ} (hj : j ≤ 9) :
    Integrable (jet O k X j) J.M.P :=
  ((weight_bound O J hx).1.const_mul _).mono' (jet_meas O k hx hj).aestronglyMeasurable
    (ae_of_all _ (jet_bound O k hx hj))

lemma jet_eq (k : ℕ) (hx : IsPoly P.L 0 X) {j : ℕ} (hj : j ≤ 9) :
    readJet O J k X j = ∫ ζ, jet O k X j ζ ∂J.M.P := by
  refine (iter_integral (μ := J.M.P) (sample_meas O k hx) (sample_smooth O k hx) ?_).2 j hj 0
  intro s
  let R := fun (t : ℝ) ζ => largeReg P.κ (restrictSmooth 6 O.S.rg.hσ X ζ + t • test X)
  have hi (t) : Integrable (R t) J.M.P := ((Bulk.estimate O J).regulator X 0 hx.2 _).1
  refine ⟨fun ζ => remCost O * (R (s-1) ζ + R (s+1) ζ),
    ((hi _).add (hi _)).const_mul _,fun ζ t ht => ?_⟩
  exact (sample_bound O k hx ζ t).trans (mul_le_mul_of_nonneg_left
    (largeReg_line P.κp.le _ _ (by rwa [Metric.mem_ball,Real.dist_eq] at ht)) (remCost_nn O))

lemma read_bound (k : ℕ) (hx : IsPoly P.L 0 X) {j : ℕ} (hj : j ≤ 9) :
    ‖readJet O J k X j‖ ≤ j.factorial * remCost O * 2^X.card := by
  rw [jet_eq O J k hx hj]
  obtain ⟨hi,hb⟩ := weight_bound O J hx
  refine (norm_integral_le_of_norm_le (hi.const_mul _) (ae_of_all _ (jet_bound O k hx hj))).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (mul_nonneg (by positivity) (remCost_nn O))

end
end ConformalPhi4.Flow.FC.UV.Coupling
