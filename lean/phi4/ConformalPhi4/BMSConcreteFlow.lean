import ConformalPhi4.BMSLayerSymmetry
import ConformalPhi4.BMSRealKernels
import ConformalPhi4.BMSConcreteCritical
import ConformalPhi4.BMSConcreteReference

/-! B12 在每层都用同一个零层坐标空间。 -/

open MeasureTheory
open scoped ENNReal
namespace ConformalPhi4.BMS

noncomputable section
open Flow Flow.FC Tiling Classical

structure RG where
  σ : ℕ
  hσ : 2 ≤ σ
  L : ℕ
  odd : Odd L
  ε : ℝ
  pos : 0 < ε
  gbar : ℝ
  gp : 0 < gbar
  K₁ : ℝ
  K₀ : ℝ
  Cₗ : ℝ
  A : ℝ
  κ : ℝ
  κ' : ℝ
  c : ℝ
  cₗ : ℝ
  es : ℝ
  er : ℝ
  p : ℝ
  cw : ℝ
  wp : 0 < cw

namespace RG

variable (s : RG)

theorem Lpos : 0 < s.L := s.odd.pos
theorem L1 : 1 ≤ (s.L : ℝ) := by exact_mod_cast (s.Lpos : 1 ≤ s.L)

abbrev h := activityRadius s.c s.gbar
abbrev t := referenceRadius s.L s.ε
abbrev d := scalingDimension s.ε
abbrev q := (s.L : ℝ) ^ s.ε
abbrev lam := (s.L : ℝ) ^ ((3 + s.ε) / 2)
abbrev a := s.ε ^ (3 / 2 : ℝ)
abbrev b := s.ε ^ (2 - 1 / 64 : ℝ)
abbrev r := s.ε ^ (11 / 4 - 1 / 64 : ℝ)
abbrev contraction := (s.L : ℝ) ^ (-(1 / 4) : ℝ)
abbrev Input := StepInput s.σ s.hσ
abbrev Adm := InStepRange (hσ := s.hσ) s.L s.A s.A s.κ s.c s.ε s.gbar (1/64) (1/64)
abbrev Rem := ↥(remainderSpace (hσ := s.hσ) s.L 0 s.h s.κ s.t)

instance remGroup : NormedAddCommGroup s.Rem :=
  remainderNormedAddCommGroup s.Lpos (pow_pos s.pos 2)
instance remSpace : NormedSpace ℝ s.Rem :=
  remainderNormedSpace s.Lpos (pow_pos s.pos 2)

abbrev Point := State s.Rem realKernelSpace
abbrev size (u : s.Point) := boxNorm s.ε s.cw u

theorem rem_class (R : s.Rem) : RemainderClass s.L 0 s.h s.κ s.t R.val := R.property

theorem norm_rem (R : s.Rem) : ENNReal.ofReal ‖R‖ =
    max (ENNReal.ofReal (s.ε ^ 2) * globalFieldNorm s.L 0 0 s.h s.κ R.val)
      (globalZeroNorm s.L 0 0 s.t R.val) :=
  ENNReal.ofReal_toReal (remainderENorm_ne_top (s.ε ^ 2) R)

def input (u : s.Point) : s.Input :=
  ⟨(s.gbar : ℂ) + (u.1 : ℂ), (u.2.1 : ℂ), toWeighted u.2.2.2.val, u.2.2.1.val⟩

theorem real_input (u : s.Point) : RealInput s.L 0 (s.input u) :=
  ⟨by simp [input], rfl, realKernelSpace_rep _, fun X _ => (s.rem_class u.2.2.1).real X⟩

structure Shell where
  D : CovarianceData s.K₁ s.σ s.L s.ε
  M : FluctuationLaw D
  v : WeightedKernels
  hv : CovarianceKernels s.L s.ε D.cov v
  vn : v.kernelNorm ≤ s.cw / 8
  H : StepEstimates s.K₁ s.K₀ s.Cₗ s.A s.κ s.κ' s.c s.cₗ s.es s.er
    s.σ s.L s.hσ s.odd s.ε s.gbar s.p (1/64) D M

namespace Shell
variable {s} (J : s.Shell)

def v0 : realKernelSpace := ⟨ofWeighted J.v, by
  apply (WeightedKernels.real_rep_iff J.v).1
  intro p
  filter_upwards [J.hv p] with x hx
  rw [hx]
  rfl⟩

def step (u : s.Input) : s.Input :=
  concreteStep s.L s.odd s.d J.D.cov J.M.P id J.v u

abbrev out (u : s.Point) := J.step (s.input u)

theorem rem_out {u : s.Point} (hu : s.Adm (s.input u)) :
    RemainderClass s.L 1 s.h s.κ s.t (J.out u).R :=
  J.H.concreteRemainderClass _ J.v (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num)
    hu J.hv (s.real_input u)

def update (u : s.Point) : s.Rem :=
  if hu : s.Adm (s.input u) then
    ⟨relabelRemainder s.L 0 1 (J.out u).R, (J.rem_out hu).relabel s.Lpos⟩
  else 0

theorem update_val {u : s.Point} (hu : s.Adm (s.input u)) :
    (J.update u).val = relabelRemainder s.L 0 1 (J.out u).R := by
  rw [update, dif_pos hu]

def flow : FlowMap s.Rem realKernelSpace where
  θ := 2 - s.q
  lam := s.lam
  xi u := (J.out u).g.re - s.gbar - (2 - s.q) * u.1
  rho u := (J.out u).m.re - s.lam * u.2.1
  U := J.update
  v0 := J.v0
  lin := realKernelDilation s.L1 s.d

theorem flow_kernel (u : s.Point) :
    toWeighted (J.flow.f u).2.2.2.val = (J.out u).w := by
  apply weighted_ext
  rw [toWeighted_data]
  rfl

set_option maxHeartbeats 1200000 in
theorem flow_eq {u : s.Point} (hu : s.Adm (s.input u)) :
    s.input (J.flow.f u) =
      { J.out u with R := relabelRemainder s.L 0 1 (J.out u).R } := by
  have hr : RealInput s.L 1 (J.out u) :=
    (J.H.stepRegularity (1/64) _ _ (by norm_num) (by norm_num) hu J.hv).2.2 (s.real_input u)
  have hg : s.gbar + (J.flow.f u).1 = (J.out u).g.re := by
    change s.gbar + ((2 - s.q) * u.1 + ((J.out u).g.re - s.gbar - (2 - s.q) * u.1)) = _
    ring
  have hm : (J.flow.f u).2.1 = (J.out u).m.re := by
    change s.lam * u.2.1 + ((J.out u).m.re - s.lam * u.2.1) = _
    ring
  unfold input
  rw [← Complex.ofReal_add, hg, hm, Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hr.1),
    Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hr.2.1), J.flow_kernel]
  have he : (J.flow.f u).2.2.1.val = _ := J.update_val hu
  rw [he]

theorem lin_bound (w : realKernelSpace) : ‖J.flow.lin w‖ ≤ s.contraction * ‖w‖ :=
  kernelDilation_bound s.L1 s.pos.le w.val

theorem w_bound (hL : 4096 ≤ (s.L : ℝ)) (w : realKernelSpace) (hw : ‖w‖ ≤ s.cw) :
    ‖J.flow.v0 + J.flow.lin w‖ ≤ s.cw * (1/4) := by
  rw [← mul_div_assoc, mul_one]
  exact kernel_quarter_box hL s.pos.le (ofWeighted J.v) w.val
    (norm_ofWeighted J.v).le hw J.vn

end Shell

def maps (J : ℕ → s.Shell) : ℕ → FlowMap s.Rem realKernelSpace := fun i => (J i).flow

/-- 由同一归一化噪声的各层协方差和 B5、B12，取出一族实际一步。 -/
theorem exists_shells (D : CD) {Kv γ G : ℝ} (hKv : Kv ≤ s.cw / 8)
    (hcov : ∀ i, ∃ d : CovarianceData s.K₁ s.σ s.L s.ε,
      (d.Γ : E3 → ℝ) = noiseGamma D s.L i ∧
      (d.C : E3 → ℝ) = noiseCovariance D s.L i ∧
      (d.Cp : E3 → ℝ) = noiseCovariance D s.L (i + 1) ∧ Nonempty (FluctuationLaw d))
    (hest : ∀ (d : CovarianceData s.K₁ s.σ s.L s.ε) (M : FluctuationLaw d),
      LocalEstimates s.K₁ s.K₀ Kv s.Cₗ s.A s.κ s.κ' s.c γ G s.σ s.L s.hσ s.ε s.gbar s.p d M ∧
      StepEstimates s.K₁ s.K₀ s.Cₗ s.A s.κ s.κ' s.c s.cₗ s.es s.er
        s.σ s.L s.hσ s.odd s.ε s.gbar s.p (1/64) d M) :
    ∃ J : ℕ → s.Shell, ∀ i,
      ((J i).D.Γ : E3 → ℝ) = noiseGamma D s.L i ∧
      ((J i).D.C : E3 → ℝ) = noiseCovariance D s.L i ∧
      ((J i).D.Cp : E3 → ℝ) = noiseCovariance D s.L (i + 1) := by
  refine Classical.axiomOfChoice (r := fun i (j : s.Shell) =>
    (j.D.Γ : E3 → ℝ) = noiseGamma D s.L i ∧
    (j.D.C : E3 → ℝ) = noiseCovariance D s.L i ∧
    (j.D.Cp : E3 → ℝ) = noiseCovariance D s.L (i + 1)) ?_
  intro i
  obtain ⟨d, hΓ, hC, hCp, ⟨M⟩⟩ := hcov i
  obtain ⟨v, hv, hn⟩ := (hest d M).1.vBound
  exact ⟨⟨d, M, v, hv, hn.trans hKv, (hest d M).2⟩, hΓ, hC, hCp⟩

end RG
end
end ConformalPhi4.BMS
