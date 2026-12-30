import ConformalPhi4.WardLineEstimate
import ConformalPhi4.WardStar

/-! Smallness of the unperturbed line at every depth, uniformly in the tuned bare coupling. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open Tiling BMS
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ}

theorem Scale.ratio (S : D.Scale P ε) :
    (S.rg.t/S.rg.h)^9 ≤ P.starCost * ε^(9/4:ℝ) := by
  have hl := zero_lt_one.trans P.L1
  have hg := S.pos
  have hc := P.cp
  have ht : S.rg.t ≤ (P.L:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le P.L1.le
      (by linarith [S.small.range.2] : (3+ε)/4 ≤ 1)).trans_eq (Real.rpow_one _)
  have hpow : (D.center P.L ε ^ (1/4:ℝ))^9 = D.center P.L ε ^ (9/4:ℝ) := by
    rw [← Real.rpow_mul_natCast hg.le]; congr 1; norm_num
  have he : S.rg.t / S.rg.h = S.rg.t / P.c * D.center P.L ε ^ (1/4:ℝ) := by
    change S.rg.t / (P.c * D.center P.L ε ^ (-(1/4):ℝ)) = _
    rw [Real.rpow_neg hg.le]; field_simp
  rw [he,mul_pow,hpow,Plan.starCost,mul_assoc]
  have hn : 0 ≤ S.rg.t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact mul_le_mul (pow_le_pow_left₀ (div_nonneg hn hc.le)
    (div_le_div_of_nonneg_right ht hc.le) 9) (S.scales.upper_pow (by norm_num : (0:ℝ) ≤ 9/4))
    (by positivity) (by positivity)

def costField (P : Plan N) (x : ℝ) :=
  ENNReal.ofReal (P.CL*x^(1/2:ℝ)) + ENNReal.ofReal (P.A*x^(3/4-ηB))
def costZero (P : Plan N) (x : ℝ) :=
  ENNReal.ofReal (P.CL*x^2) + ENNReal.ofReal (P.A*x^(11/4-ηB))

theorem costs_small (P : Plan N) (B : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ ε in 𝓝[>] 0, P.A*ε ≤ 1 ∧ P.starCost * ε^(9/4:ℝ) ≤ 1 ∧
      ∀ x ∈ Ioc 0 (P.A*ε),
        costField P x + ENNReal.ofReal (B*x^(1/4:ℝ)) ≤ ENNReal.ofReal d ∧
        ENNReal.ofReal P.K₀ * (costZero P x + costField P x) + ENNReal.ofReal (B*x) ≤
          ENNReal.ofReal d := by
  let f := fun x : ℝ => P.CL*x^(1/2:ℝ) + P.A*x^(3/4-ηB) + |B| * x^(1/4:ℝ)
  let g := fun x : ℝ => P.K₀*(P.CL*x^2 + P.A*x^(11/4-ηB) +
      (P.CL*x^(1/2:ℝ) + P.A*x^(3/4-ηB))) + |B| * x
  have hf : Continuous f := by unfold f ηB; fun_prop (disch := norm_num)
  have hg : Continuous g := by unfold g ηB; fun_prop (disch := norm_num)
  have h₁ : f 0 = 0 := by norm_num [f,ηB,Real.zero_rpow]
  have h₂ : g 0 = 0 := by norm_num [g,ηB,Real.zero_rpow]
  have hb : ∀ᶠ x in 𝓝[>] (0:ℝ), f x ≤ d ∧ g x ≤ d :=
    eventually_nhdsWithin_of_eventually_nhds (((hf.tendsto 0).eventually_le_const
      (h₁.trans_lt hd)).and ((hg.tendsto 0).eventually_le_const (h₂.trans_lt hd)))
  obtain ⟨b,hb',hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hb
  have ht : Tendsto (fun e : ℝ => P.A*e) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).const_mul P.A
  filter_upwards [ht.eventually_le_const one_pos,ht.eventually_le_const hb',
    eventually_power_le P.starCost one_pos (by norm_num : (0:ℝ)<9/4)] with ε he he' hstar
  refine ⟨he,by simpa only [Real.rpow_zero,mul_one] using hstar,fun x hx => ?_⟩
  obtain ⟨hF,hG⟩ := hb (show x ∈ Ioc 0 b from ⟨hx.1,hx.2.trans he'⟩)
  have hC := P.Cp
  have hA := P.Ap
  have hK := P.kp
  have hx₀ := hx.1
  have hu : B*x^(1/4:ℝ) ≤ |B| * x^(1/4:ℝ) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hv := mul_le_mul_of_nonneg_right (le_abs_self B) hx₀.le
  constructor
  · refine (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hu)).trans
      (le_trans ?_ (ENNReal.ofReal_le_ofReal hF))
    unfold f costField
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  · refine (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hv)).trans
      (le_trans ?_ (ENNReal.ofReal_le_ofReal hG))
    unfold g costField costZero
    rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul hK.le,
      ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]

namespace Dynamics.Critical

variable (H : A.Critical g m) (he : P.A*ε ≤ 1)
include H he

theorem step_line (k : ℕ) {y : Blk} (w : ∀ X, Activity A.S.rg.σ A.S.rg.hσ X)
    (hw : SupportedOnPolymers P.L 0 (fun X => w X))
    (hv : globalFieldNorm P.L 0 0 A.S.rg.h P.κ (fun X => w X) ≠ ⊤)
    (hy : ∀ X, y ∉ X → ∀ φ, w X φ = 0) :
    ∃ K : ∀ X, Activity A.S.rg.σ A.S.rg.hσ X,
      (fun X => (K X).toFun) = A.bulkInput g m k ∧
      Nonempty (StepLine A.J.M P.odd (A.input g m k) K w y) := by
  obtain ⟨K,hK⟩ := H.represents k
  have hs : SupportedOnPolymers P.L 0 (fun X => K X) := by
    rw [hK]; exact stepInputK_supported _ (H.adm k).support
  have hf : globalFieldNorm P.L 0 0 A.S.rg.h P.κ (fun X => K X) ≠ ⊤ := by
    rw [hK]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) (H.input_bounds he k).1
  have hh : 0 < A.S.rg.h := mul_pos P.cp (Real.rpow_pos_of_pos A.S.pos _)
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  exact ⟨K,hK,A.local_est.stepLine P.κp.le A.alpha_nonneg P.odd hd A.S.pos hh
    (H.couplings he k) hs hw hf hv hy⟩

theorem cost_le (k : ℕ) {B d : ℝ} (hr : P.starCost * ε^(9/4:ℝ) ≤ 1)
    (hc : ∀ x ∈ Ioc 0 (P.A*ε),
        costField P x + ENNReal.ofReal (B*x^(1/4:ℝ)) ≤ ENNReal.ofReal d ∧
        ENNReal.ofReal P.K₀ * (costZero P x + costField P x) + ENNReal.ofReal (B*x) ≤
          ENNReal.ofReal d)
    {K : ∀ X, Activity A.S.rg.σ A.S.rg.hσ X} (hK : (fun X => (K X).toFun) = A.bulkInput g m k)
    (w : ∀ X, Activity A.S.rg.σ A.S.rg.hσ X) :
    let a := stepCost K w P.L ε (D.center P.L ε) P.κ P.c P.K₀ B 0
    a.1 ≤ ENNReal.ofReal d ∧ a.2 ≤ ENNReal.ofReal d := by
  obtain ⟨hf,hz⟩ := H.input_bounds he k
  obtain ⟨h₁,h₂⟩ := hc _ A.S.range
  have ht := ENNReal.ofReal_le_ofReal (A.S.ratio.trans hr)
  rw [ENNReal.ofReal_one] at ht
  simp only [stepCost,lineSize,norm_zero,ENNReal.ofReal_zero,zero_mul,add_zero,hK]
  exact ⟨(add_le_add hf le_rfl).trans h₁,(add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hz
      ((mul_le_of_le_one_left zero_le ht).trans hf)) zero_le) le_rfl).trans h₂⟩

end Dynamics.Critical
end
end ConformalPhi4.Flow.FC.DCutoff
