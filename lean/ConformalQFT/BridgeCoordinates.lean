import ConformalQFT.BridgePlan
import ConformalQFT.MovingEquilibrium

/-! The two autonomous maps are compared in the coordinates of the
reference shell. Recentring preserves the physical couplings, the kernel
and the actual remainder function. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6400
set_option Elab.async false
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε b : ℝ}
    (A : D.Dynamics P ε) (hb : 0 < b)

def enlarged : RG := { A.S.rg with gbar := b, gp := hb, c := 2*P.c }

lemma new_scales (hlo : N.lo*ε ≤ b) (hhi : b ≤ N.hi*ε) :
    (enlarged A hb).Scales N.lo N.hi P.cap := by
  have h := A.S.scales
  exact ⟨h.lo_pos,hlo,hhi,h.small,h.large,h.qmax,h.Kp,h.Cp,h.K1p,h.Dn,h.kern,
    h.amp,h.lin,h.cost⟩

lemma cost_a : P.K₀ * Real.log P.L ≤ P.cap := by
  have h := Real.log_pos P.L1
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right N.krp.le) h.le).trans
    ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))

lemma new_budget (hlo : N.lo*ε ≤ b) (hhi : b ≤ N.hi*ε)
    (J : (enlarged A hb).Shell) (hf : (enlarged A hb).q - 1 = (enlarged A hb).q^2*J.av*b) :
    (enlarged A hb).Budget J.av P.cap P.K P.C := by
  have h := new_scales A hb hlo hhi
  exact h.budget hf ((J.coefficients h.box).1.trans (cost_a (P := P))) (le_max_left ..)

lemma radius_compare (hgap : |b-A.S.rg.gbar| ≤ 1/32*A.S.rg.a) :
    A.S.rg.h ≤ (enlarged A hb).h := by
  let s := A.S.rg
  have h : b ≤ 2*s.gbar := by
    unfold s; linarith [A.budget.box.quartic,A.S.pos,(abs_le.mp hgap).2]
  have ht := Real.rpow_le_rpow_of_nonpos hb h (by norm_num : (-(1/4):ℝ) ≤ 0)
  rw [Real.mul_rpow zero_le_two s.gp.le] at ht
  have ha : (1/2:ℝ) ≤ 2^(-(1/4):ℝ) := by
    simpa only [Real.rpow_neg_one,one_div] using
      Real.rpow_le_rpow_of_exponent_le (one_le_two (α := ℝ)) (by norm_num : (-1:ℝ) ≤ -(1/4))
  have h₁ := (mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg s.gp.le (-(1/4):ℝ))).trans ht
  change P.c * s.gbar^(-(1/4):ℝ) ≤ 2*P.c * b^(-(1/4):ℝ)
  linarith only [mul_le_mul_of_nonneg_left h₁ P.cp.le]

lemma restrict_norm {h h' κ : ℝ} {L : ℕ} (R : RemainderData 6 (by decide))
    (hh : 0 ≤ h) (hle : h ≤ h') :
    globalFieldNorm L 0 0 h κ R ≤ globalFieldNorm L 0 0 h' κ R := by
  refine polymerNorm_mono_poly (fun X _ => iSup_mono fun φ => ENNReal.div_le_div_right ?_ _)
  unfold fieldJet activityJet
  exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (pow_le_pow_left₀ hh hle _) (by positivity)))
    zero_le

def recenter (hr : A.S.rg.h ≤ (enlarged A hb).h) (x : (enlarged A hb).Point) :
    A.S.rg.Point := by
  have h := (enlarged A hb).rem_class x.2.2.1
  have hp : 0 < A.S.rg.h := Volume.h_pos A
  exact ⟨b+x.1-A.S.rg.gbar,x.2.1,⟨x.2.2.1.val,h.support,h.symmetry,h.regular,h.real,
    ne_top_of_le_ne_top h.field (restrict_norm _ hp.le hr),h.zeroField⟩,x.2.2.2⟩

variable (hr : A.S.rg.h ≤ (enlarged A hb).h)

theorem recenter_input (x : (enlarged A hb).Point) :
    A.S.rg.input (recenter A hb hr x) = (enlarged A hb).input x := by
  simp only [RG.input,recenter,← Complex.ofReal_add,add_sub_cancel]
  rfl

lemma rem_le (x : (enlarged A hb).Point) :
    ‖(recenter A hb hr x).2.2.1‖ ≤ ‖x.2.2.1‖ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg _),A.S.rg.norm_rem,(enlarged A hb).norm_rem]
  exact max_le_max (mul_le_mul_of_nonneg_left (restrict_norm _ (Volume.h_pos A).le hr) zero_le) le_rfl

lemma recenter_size (hgap : |b-A.S.rg.gbar| ≤ 1/32*A.S.rg.a)
    {x : (enlarged A hb).Point} (hx : (enlarged A hb).size x ≤ 1/4)
    (hg : |x.1| ≤ 1/16*A.S.rg.a) :
    A.S.rg.size (recenter A hb hr x) ≤ 1/4 ∧ |(recenter A hb hr x).1| ≤ 1/8*A.S.rg.a := by
  let s := A.S.rg
  let y := recenter A hb hr x
  have hq : |y.1| ≤ 1/8*s.a := by
    change |b+x.1-s.gbar| ≤ _
    rw [add_sub_right_comm]
    refine (abs_add_le ..).trans ?_
    change |b-s.gbar| ≤ 1/32*s.a at hgap
    change |x.1| ≤ 1/16*s.a at hg
    linarith [s.ap]
  have ht := (enlarged A hb).coord x
  have hm : |y.2.1| ≤ 1/4*s.b := ht.2.1.trans (mul_le_mul_of_nonneg_right hx s.bp.le)
  have hh : ‖y.2.2.1‖ ≤ 1/4*s.r :=
    (rem_le A hb hr x).trans (ht.2.2.1.trans (mul_le_mul_of_nonneg_right hx s.rp.le))
  have hw : ‖y.2.2.2‖ ≤ 1/4*s.cw := ht.2.2.2.trans (mul_le_mul_of_nonneg_right hx s.wp.le)
  refine ⟨?_,hq⟩
  change max |y.2.1/s.b| (max |y.1/s.a| (max (‖y.2.2.1‖/s.r) (‖y.2.2.2‖/s.cw))) ≤ _
  rw [abs_div,abs_div,abs_of_pos s.ap,abs_of_pos s.bp]
  exact max_le ((div_le_iff₀ s.bp).mpr hm) (max_le ((div_le_iff₀ s.ap).mpr (by linarith [s.ap]))
    (max_le ((div_le_iff₀ s.rp).mpr hh) ((div_le_iff₀ s.wp).mpr hw)))

theorem recenter_step {J : (enlarged A hb).Shell} {I : A.S.rg.Shell}
    (hd : J.D.cov = I.D.cov) (hm : J.M.P = I.M.P) (hv : J.v = I.v)
    {x : (enlarged A hb).Point}
    (hx : (enlarged A hb).Adm ((enlarged A hb).input x))
    (hy : A.S.rg.Adm (A.S.rg.input (recenter A hb hr x))) :
    recenter A hb hr (J.flow.f x) = I.flow.f (recenter A hb hr x) := by
  apply Moving.input_injective
  rw [recenter_input,J.flow_eq hx,I.flow_eq hy]
  unfold RG.Shell.out RG.Shell.step
  rw [hd,hm,hv,recenter_input]
  rfl

end
end ConformalQFT.Lattice.Bridge
