import ConformalQFT.BridgeSeries
import ConformalQFT.BridgeSelect
import ConformalPhi4.WardBulkPlane

/-! Identification of the scalar limit in the mesh recursion. Change
the covariance at the last step or at the first step of the same
finite integral. On the early path the input converges to the same
point as the critical reference trajectory. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Mesh (low continuumCov prefixLimit)
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6600
set_option Elab.async false
attribute [local irreducible] RG.Shell.step Dg Volume.fibreLoss series Mesh.Quotient.Ordinary.continuousRun

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε b m T : ℝ} (A : D.Dynamics P ε)

lemma reference_limit {y z : A.S.rg.Point} (hy : A.stays y) (hz : A.stays z) :
    ∃ v : A.S.rg.Point, Tendsto (fun n => A.S.rg.size (A.J.flow.f^[n] y - v)) atTop (𝓝 0) ∧
      Tendsto (fun n => A.S.rg.size (A.J.flow.f^[n] z - v)) atTop (𝓝 0) := by
  obtain ⟨v,hv⟩ := trajectory_limit A y hy
  refine ⟨v,hv,?_⟩
  have h := (close_paths A hz hy).add hv
  rw [zero_add] at h
  refine squeeze_zero (fun _ => A.S.rg.size_nn _) (fun n => ?_) h
  have he := A.S.rg.size_add (A.J.flow.f^[n] z - A.J.flow.f^[n] y) (A.J.flow.f^[n] y - v)
  erw [sub_add_sub_cancel (A.J.flow.f^[n] z) (A.J.flow.f^[n] y) v] at he
  exact he

theorem identify [NeZero P.L] {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {u : 𝓢(R3,ℝ)}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (Shell.profile F (power ε) ‖p‖ : ℂ))
    (hz : ∀ z, 1/128 ≤ ‖z‖ → u z = 0)
    (hd : ∀ z : R3, 1 < ‖z‖ → DCutoff.eval A.J.D.C z = low F (power ε) z)
    (h : Estimates A T) (hpass : Convergent A) {U : DCutoff}
    (hnz : ∃ x, U.g x ≠ 0) (hs : Narrow P U ε)
    {m₀ : ℝ} {ν : ConformalQFT.Law} (hc : A.Critical (D.center P.L ε) m₀)
    (hν : D.IsLimit (dim ε) (D.center P.L ε) m₀ P.L ν)
    {I J : A.S.rg.Shell} (hcov : I.D.cov = continuumCov F (power ε)) (hl : Links A I J)
    (hb : 0 < b) {x : ℕ → A.S.rg.Point} (hx : Start A I b m x)
    {v : A.S.rg.Point} (hv : Tendsto (fun n => A.S.rg.size (x n-v)) atTop (𝓝 0))
    (f : Test) (hf : HasCompactSupport f) (V : Sm)
    (hV : ∀ z, DCutoff.eval V z = ∫ y, prefixLimit F u (power ε) y * f (z-y)) :
    ∀ᶠ r : ℕ in atTop, Tendsto (series A I v (Volume.window r) f V) atTop
      (𝓝 ((∫ φ, Real.exp (φ f) ∂ν : ℝ):ℂ)) := by
  have hC (z : R3) : DCutoff.eval I.D.C z = low F (power ε) z :=
    congrFun (congrArg Cov.C hcov) z.ofLp
  have hC' := fun z (_ : 1 < ‖z‖) => hC z
  have hV' : Shifted I.D.C u ε f V := by
    intro z
    rw [hV]; simp_rw [hC]; rfl
  have hr := h.2.2.1
  have ha := h.2.2.2.1
  have ht := stays A hb ha hr hl hx hnz hs
  obtain ⟨w,hw,hw'⟩ := reference_limit A hc.1 ht
  let y := earlyPath A J x
  have hy : Trajectory A A.J y := trajectory A _ ht
  have hp (k) := prefix_early A hb ha hr.toRoom hl hx k (fun i _ => (hy i).1)
  have hsize (i) : A.S.rg.size (A.J.flow.f (y i)) ≤ 1/4 := by
    rw [(hy i).2]; exact (hy _).1
  obtain ⟨V₀,hV₀,hearly⟩ := series_limit A hB hF hn hu hz h hpass hb
    A.J A.J A.next rfl A.next y hy hp hsize w hw' hC' hd f hf
  obtain ⟨V₁,hV₁,hlate⟩ := series_limit A hB hF hn hu hz h hpass (s := 0) hb
    I J hl.1 hl.2.1 hl.2.2 x hx.2.1 (prefix_late A hb ha hr.toRoom hl.1 hx)
    (switch_size A J hx hs.1 hs.2.1) v hv hC' hC' f hf
  have href := reference_series A hB hF hn hu hz h hpass hd A.S.pos hc hν w hw f hf hV₀
  rw [hV₁.unique hV'] at hlate
  filter_upwards [hearly,hlate,href] with r he hl hr
  exact hl.transfer he hr

end
end ConformalQFT.Lattice.Bridge
