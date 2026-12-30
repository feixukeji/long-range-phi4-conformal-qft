import ConformalQFT.BridgeLawSpace
import ConformalQFT.BridgeLawSmooth
import ConformalQFT.BridgeLawRegulator

/-! Periodic Gaussian laws for the continuum bridge. Box averages give
a positive Gram function; the smoothness of its Hilbert realization
allows the use of the whole-space white noise construction. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory ProbabilityTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Adj observe liftedRegion Lift localRing Mode lower rep)
open scoped InnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5700
set_option Elab.async false

variable {K ε : ℝ} {L a : ℕ} {d : CovarianceData K 6 L ε}

lemma periodic_samples {γ : Measure Sm} {r : ℝ}
    (hg : IsGaussianProcess (fun x φ => DCutoff.eval φ x) γ)
    (hc : ∀ x y : R3, ∫ φ, DCutoff.eval φ x * DCutoff.eval φ y ∂γ =
      summed d r (x.ofLp - y.ofLp)) :
    ∀ᵐ φ ∂γ, φ ∈ DCutoff.periodicSet r := by
  let e := fun x φ => DCutoff.eval φ x
  have hi (x y) : Integrable (fun φ => e x φ * e y φ) γ :=
    (hg.hasGaussianLaw_eval x).memLp_two.integrable_mul (hg.hasGaussianLaw_eval y).memLp_two
  have he (x : R3) (z : Volume.Grid) : ∀ᵐ φ ∂γ, e (x + DCutoff.shift r z) φ = e x φ := by
    let y := x + DCutoff.shift r z
    have ht (u) : (∫ φ, (e y φ - e x φ) * e u φ ∂γ) = 0 := by
      simp only [sub_mul]
      rw [integral_sub (hi y u) (hi x u),hc,hc,sub_eq_zero]
      have heq : y.ofLp - u.ofLp = x.ofLp - u.ofLp + DCutoff.move r z := by
        change x.ofLp + DCutoff.move r z - u.ofLp = _
        abel
      rw [heq]
      exact DCutoff.images_periodic ..
    have hm (u) : Integrable (fun φ => (e y φ - e x φ) * e u φ) γ := by
      simp only [sub_mul]; exact (hi y u).sub (hi x u)
    have h₀ : (∫ φ, (e y φ - e x φ) * (e y φ - e x φ) ∂γ) = 0 := by
      simp only [mul_sub]
      rw [integral_sub (hm y) (hm x),ht,ht,sub_zero]
    have hi' : Integrable (fun φ => (e y φ - e x φ) * (e y φ - e x φ)) γ := by
      simp only [mul_sub]; exact (hm y).sub (hm x)
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun φ => mul_self_nonneg _) hi').mp h₀]
      with φ hφ
    exact sub_eq_zero.mp (mul_self_eq_zero.mp hφ)
  filter_upwards [ae_all_iff.mpr (fun z : Volume.Grid =>
    ae_all_iff.mpr (fun n => he (TopologicalSpace.denseSeq R3 n) z))] with φ hφ
  intro x z
  have hf : (fun u => DCutoff.eval φ (u + DCutoff.shift r z)) = DCutoff.eval φ :=
    (TopologicalSpace.denseRange_denseSeq R3).equalizer
      ((DCutoff.eval_cont φ).comp (continuous_id.add continuous_const))
      (DCutoff.eval_cont φ) (funext (hφ z))
  exact congrFun hf x

theorem periodic_exists (M : FluctuationLaw d) (hL : 1 ≤ L) (ha : 3 ≤ a) :
    ∃ γ : Measure Sm, Periodic d.Γ ((a:ℝ)*L) γ := by
  let r := (a:ℝ)*L
  have hr : 0 < r := by
    have : 0 < a := by omega
    unfold r; positivity
  obtain ⟨H,_,_,_,k,hd,hk⟩ := realize_sum M hr
  have hs := feature_smooth (summed_smooth d hr) hk
  have : TopologicalSpace.SeparableSpace H :=
    hd.isSeparable_iff.mp (TopologicalSpace.isSeparable_range hs.continuous).span
  obtain ⟨γ,hγ,hg,hz,hc⟩ := White.exists_law hs
  have hgp := hg.comp_right (WithLp.ofLp : R3 → E3)
  have he (x y : R3) : (∫ φ, DCutoff.eval φ x * DCutoff.eval φ y ∂γ) =
      summed d r (x.ofLp - y.ofLp) := (hc x.ofLp y.ofLp).trans (hk _ _)
  exact ⟨γ,hγ,hgp,fun x => hz x.ofLp,fun x y => he x y,periodic_samples hgp he⟩

end
end ConformalQFT.Lattice.Bridge
