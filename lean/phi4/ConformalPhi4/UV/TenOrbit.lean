import ConformalPhi4.UV.TenPlans
import ConformalPhi4.UV.OrderLayer
import ConformalPhi4.BMSOrbitData

/-! 只有一条轨道。十阶余项估计从裸初值零出发，在九阶轨道上
逐步验证。这样不需要把两个不同的调谐质量事后识别。 -/
open Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 1700000

namespace RG

/-- 余项在 d 阶混合范数中的四分之一盒。 -/
structure Strong (s : RG) (d : ℕ) (R : RemainderData s.σ s.hσ) : Prop where
  regular : ∀ X, IsPoly s.L 0 X → ∃ K : Order.Activity d s.σ s.hσ X, K.toFun = R X
  field : s.E * Order.globalFieldNorm d s.L 0 0 s.h s.κ R ≤ ENNReal.ofReal (s.r/4)
  zero : Order.globalZeroNorm d s.L 0 0 s.t R ≤ ENNReal.ofReal (s.r/4)

variable {s : RG} {d : ℕ} {u : s.Input}

theorem strong_zero (s : RG) (d : ℕ) : s.Strong d (fun _ _ => 0) := by
  have hz (X : Finset Blk) : ∃ K : Order.Activity d s.σ s.hσ X, K.toFun = fun _ => 0 := by
    refine ⟨⟨fun _ => 0,contDiff_const,?_,?_⟩,rfl⟩
    · intro j _ φ
      simp [sharp,iteratedFDeriv_fun_zero]
    · intro j _ φ
      simp [sharp,iteratedFDeriv_fun_zero]
  refine ⟨fun X _ => hz X,?_,?_⟩ <;>
    simp [Order.globalFieldNorm,Order.globalZeroNorm,Order.fieldNorm,Order.zeroFieldNorm,
      Order.fieldJet,polymerNorm,sharp,iteratedFDeriv_fun_zero]

theorem Strong.adm (h : s.Strong d u.R) (ha : s.Adm u) (hb : s.Box) :
    Order.InStepRange d s.L s.A s.A s.κ s.c s.ε s.gbar (1/64) ηB u := by
  have hr := s.rp
  have le : s.r/4 ≤ 2*s.r := by linarith
  refine ⟨ha.couplings,ha.kernels,ha.symmetry,ha.support,h.regular,?_,
    h.zero.trans (ENNReal.ofReal_le_ofReal (le.trans hb.zero))⟩
  have hf := h.field.trans (ENNReal.ofReal_le_ofReal (le.trans hb.field))
  rw [ENNReal.ofReal_mul (sq_nonneg _)] at hf
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (pow_pos s.pos 2)).ne'
    ENNReal.ofReal_ne_top).mp hf

/-- 仅更换两个分析常数以便使用十阶的数值预算。 -/
def withCost (s : RG) (K C : ℝ) : RG := {s with K₀ := K, Cₗ := C}

theorem Strong.step {K C b r R : ℝ} (J : s.Shell)
    (H : Order.StepEstimates d s.K₁ K C s.A s.κ s.κ' s.c b r R
      s.σ s.L s.hσ s.odd s.ε s.gbar 0 ηB J.D J.M)
    (hL : 65536 ≤ (s.L:ℝ)) (hB : (s.withCost K C).RemBudget)
    (ha : s.Adm u) (h : s.Strong d u.R) :
    s.Strong d (relabelRemainder s.L 0 1 (J.step u).R) := by
  let v := s.withCost K C
  have hbox : s.Box := ⟨hB.box.quartic,hB.box.mass,hB.box.kernel,hB.box.field,hB.box.zero⟩
  have hi := h.adm ha hbox
  have hreg : ∀ X, IsPoly s.L 1 X → ∃ A : Order.Activity d s.σ s.hσ X,
      A.toFun = (J.step u).R X :=
    (H.stepRegularity _ u J.v (by norm_num) (by norm_num) hi J.hv).1
  have hs (X) (hx : IsPoly s.L 1 X) : ContDiff ℝ d ((J.step u).R X) := by
    obtain ⟨A,hA⟩ := hreg X hx
    rw [← hA]; exact A.smooth
  obtain ⟨hf,hz⟩ := H.stepRemainders _ u J.v (by norm_num) (by norm_num) hi J.hv
  have hgoal : ENNReal.ofReal v.goalR ≤ ENNReal.ofReal (s.r/4) := by
    apply ENNReal.ofReal_le_ofReal
    change s.contraction * s.r ≤ s.r/4
    have hq : s.contraction ≤ 1/16 := rpow_quarter hL
    nlinarith [s.rp]
  have hr := ENNReal.ofReal_le_ofReal (show s.r/4 ≤ 2*s.r by linarith [s.rp])
  have hf₀ := h.field.trans hr
  have hz₀ := h.zero.trans hr
  refine ⟨Order.relabelRemainder_regular s.Lpos hreg,?_,?_⟩
  · rw [Order.relabelRemainder_globalFieldNorm s.Lpos _ _ _ hs]
    refine (mul_le_mul_of_nonneg_left hf (show 0 ≤ s.E from zero_le)).trans ?_
    rw [mul_add,mul_left_comm s.E]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
      (hf₀.trans le_self_add) zero_le) ?_) ((v.rem_linear hB).trans hgoal)
    unfold E
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hB.field
  · rw [Order.relabelRemainder_globalZeroNorm s.Lpos _ _ hs]
    have hcross := (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hB.cross)
      (show 0 ≤ Order.globalFieldNorm d s.L 0 0 s.h s.κ u.R from zero_le)).trans hf₀
    exact hz.trans ((add_le_add (mul_le_mul_of_nonneg_left (add_le_add hz₀ hcross) zero_le)
      (ENNReal.ofReal_le_ofReal hB.zero)).trans ((v.rem_linear hB).trans hgoal))

end RG

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}

def Orbit.Ten (O : Orbit P ε) : Prop := ∀ i, O.S.rg.Strong 10 (O.x i).R

theorem Orbit.Ten.adm {O : Orbit P ε} (h : O.Ten) (i : ℕ) :
    Order.InStepRange 10 P.L P.A P.A P.κ P.c ε O.S.gbar (1/64) ηB (O.x i) :=
  (h i).adm (O.adm i) O.S.scales.box

theorem ComparisonPlan.orbit (h : ComparisonPlan P) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ O : Orbit P ε, O.Ten := by
  obtain ⟨K,hK,hl,C,hC,b,_,r,_,R,_,_,_,_,e,he,h₁₀⟩ := h.base
  filter_upwards [eventually_smallBoxCost N.lo_pos N.hi C P.cap P.L P.odd.pos,
    Ioc_mem_nhdsGT he] with ε hc hε
  intro O
  have hs : (O.S.rg.withCost K C).Scales N.lo N.hi P.cap :=
    ⟨N.lo_pos,O.S.lower,O.S.upper,O.S.sm.range.2,P.large,Stage.qmax O.S.sm,
      hK,hC,N.kp,O.S.scales.Dn,P.kern,P.amp,hl,hc⟩
  intro i
  induction i with
  | zero => rw [O.init_r]; exact RG.strong_zero _ _
  | succ i ih =>
    have H := (h₁₀ ε hε O.S.gbar O.S.coupling_range (O.J i).D (O.J i).M).2
    rw [O.step]
    exact RG.Strong.step (O.J i) H P.large hs.rem (O.adm i) ih

end
end ConformalPhi4.BMS
