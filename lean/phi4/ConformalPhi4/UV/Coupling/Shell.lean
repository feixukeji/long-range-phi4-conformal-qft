import ConformalPhi4.UV.Coupling.Gaussian

/-! 正层实际 Gaussian 测度的耦合。ρ 只要求偶对称，不需要正性。 -/
open MeasureTheory ProbabilityTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV
open DCutoff Tiling BMS
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

namespace Coupling

lemma twice (D : CD) (s : ℝ) {f : E3 → ℝ} (hf : Continuous f) (x y : E3) :
    Cov141.sm volume (Cov141.cv volume (D.ρ : E3 → ℝ)) s f (x-y) =
      ∫ u, (D.ρ : E3 → ℝ) u * ∫ v, (D.ρ : E3 → ℝ) v *
        f (x-s • u - (y-s • v)) := by
  let r := (D.ρ : E3 → ℝ)
  have hr : Continuous r := sm_cont _
  calc
    _ = ∫ z, ∫ u, r u * r (z-u) * f (x-y-s • z) := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      beta_reduce
      rw [integral_mul_const]
      rfl
    _ = ∫ u, ∫ z, r u * r (z-u) * f (x-y-s • z) := by
      refine integral_integral_swap_of_hasCompactSupport (by fun_prop)
        (Cov141.hcs2 1 fun z u h => ?_)
      by_cases hu : 1/16 < ‖u‖
      · rw [show r u = 0 from D.ρs _ hu]; ring
      have hz : 1/16 < ‖z-u‖ := by
        rcases h with h | h <;> linarith [norm_sub_norm_le z u]
      rw [show r (z-u) = 0 from D.ρs _ hz]; ring
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      beta_reduce
      rw [← integral_const_mul,← integral_sub_left_eq_self _ volume u]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      beta_reduce
      rw [show u-v-u = -v by abel,show r (-v) = r v from D.ρe v,smul_sub,
        show x-y-(s • u-s • v) = x-s • u-(y-s • v) by abel]
      exact mul_assoc ..

end Coupling

open Coupling
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell}

theorem ReferenceShell.gamma_smooth (h : ReferenceShell O D J) (hg : O.S.D.g = D.bump)
    {k : ℕ} (hk : k ≠ 0) :
    ((O.J k).D.Γ : E3 → ℝ) = Cov141.sm volume (Cov141.cv volume (O.S.D.ρ : E3 → ℝ))
      ((P.L:ℝ)^k)⁻¹ (J.D.Γ : E3 → ℝ) := by
  have he : (J.D.Γ : E3 → ℝ) = Cov141.PU (2 * O.S.D.Δ)
      (Cov141.cv volume (O.S.D.g : E3 → ℝ)) (1 / (P.L:ℝ)) 1 := by
    funext x
    rw [h.gamma,DCutoff.P,O.S.M.delta,one_div,hg]
    refine intervalIntegral.integral_congr fun r _ => ?_
    have hu (y : E3) : D.u (euclid y) = Cov141.cv volume (D.bump : E3 → ℝ) y := by
      rw [← D.shell_eq,DCutoff.shell,cvl_apply D.bump_compact]; rfl
    rw [← map_smul euclid,hu]
  rw [O.norm.gamma,he]
  exact funext (noiseGamma_eq_Gk O.S.D P.odd.pos hk)

/-- 在同一个参考涨落上评价两步算子。 -/
theorem ReferenceShell.coupled (h : ReferenceShell O D J) (hg : O.S.D.g = D.bump)
    {k : ℕ} (hk : k ≠ 0) :
    J.M.P.map (smooth O.S.D ((P.L:ℝ)^k)⁻¹) = (O.J k).M.P := by
  let s := ((P.L:ℝ)^k)⁻¹
  have hs : 0 < s := inv_pos.mpr (pow_pos (zero_lt_one.trans P.L1) _)
  have hm := smooth_meas O.S.D s
  refine centeredGaussianSm_ext (smooth_gaussian O.S.D hs J.M) (O.J k).M.gaussian
    (fun x => ?_) (O.J k).M.centered (fun x y => ?_)
  · rw [integral_map hm.aemeasurable (ev_meas_at x).aestronglyMeasurable]
    simp only [source_eq O.S.D hs]
    exact (J.M.smearSource_gaussian (kernel_bc _ hs _)).2.1
  rw [smooth_cov O.S.D hs J.M,(O.J k).M.covariance,h.gamma_smooth hg hk]
  exact (twice O.S.D s (sm_cont J.D.Γ) x y).symm

end
end ConformalPhi4.Flow.FC.UV
