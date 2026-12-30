import ConformalPhi4.CompetStrat
import ConformalPhi4.UV.Drift
import ConformalPhi4.Volume.Variance
import ConformalPhi4.WardSourceParity

/-! 参考涨落场的有符号卷积。拉回单位尺度后微分直接移到场上。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS BMS.FluctuationLaw Volume Ward1
noncomputable section
set_option maxHeartbeats 1600000

variable {s : ℝ}

def smooth (D : CD) (s : ℝ) (φ : Sm) : Sm :=
  scl 1 s⁻¹ (cvl D.ρ (scl 1 s φ))

lemma smooth_meas (D : CD) (s : ℝ) : Measurable (smooth D s) :=
  (scl_meas _ _).comp ((cvl_meas D.ρc).comp (scl_meas _ _))

lemma smooth_apply (D : CD) (hs : 0 < s) (φ : Sm) (x : E3) :
    (smooth D s φ : E3 → ℝ) x = Cov141.sm volume D.ρ s φ x := by
  rw [smooth,scl_apply,cvl_apply D.ρc,one_mul]
  simp only [scl_apply,smul_sub,smul_inv_smul₀ hs.ne',one_mul,Cov141.sm]

lemma smooth_pa (D : CD) (hs : 0 < s) (φ : Sm) (a : MultiIndex) :
    pa a (smooth D s φ) = smooth D s (pa a φ) := by
  apply Subtype.ext
  funext x
  rw [smooth,pa_scl,scl_apply,pa_wd,pw_cvl_right D.ρc,← pa_wd,pa_scl,cvl_apply D.ρc,
    ← integral_const_mul,smooth,scl_apply,cvl_apply D.ρc]
  simp only [one_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [scl_apply,inv_pow]
  field_simp

def kernel (D : CD) (s : ℝ) (x y : E3) := nextSource s⁻¹ 0 D.ρ (x-y)

lemma kernel_bc (D : CD) (hs : 0 < s) (x : E3) : BC (kernel D s x) := by
  obtain ⟨hm,hb,R,hR⟩ := nextSource_BC (inv_pos.mpr hs) 0 (BC.ofCont (sm_cont _) D.ρc)
  obtain ⟨M,hM⟩ := hb
  refine ⟨hm.comp (measurable_const.sub measurable_id),⟨M,fun y => hM _⟩,R+‖x‖,fun y hy => ?_⟩
  exact hR (x-y) (by linarith [norm_sub_norm_le y x,norm_sub_rev x y])

lemma kernel_integral (D : CD) (hs : 0 < s) (x : E3) (F : E3 → ℝ) :
    (∫ y, kernel D s x y * F y) = ∫ z, (D.ρ : E3 → ℝ) z * F (x-s • z) := by
  rw [← integral_sub_left_eq_self (fun y => kernel D s x y * F y) volume x]
  simp only [kernel,sub_sub_cancel]
  have h := push_source (inv_pos.mpr hs) 0 D.ρ (fun z => F (x-z))
  simpa only [neg_zero,Real.rpow_zero,one_mul,inv_inv] using h

lemma source_eq (D : CD) (hs : 0 < s) (x : E3) (φ : Sm) :
    (smooth D s φ : E3 → ℝ) x = smearSource (kernel D s x) φ := by
  rw [smooth_apply D hs,smearSource,kernel_integral D hs]; rfl

end
end ConformalPhi4.Flow.FC.UV.Coupling
