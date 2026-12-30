import ConformalQFT.BridgeBand
import ConformalPhi4.Volume.Split

/-! A band with equal endpoints at depth zero has the zero law. At
positive depth the shared endpoint cancels in each periodic image. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory ProbabilityTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS
open Volume (CompactPath wrap)
open DCutoff (eval euclid shift)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500

theorem Periodic.unique {G : Sm} {r : ℝ} {γ μ : Measure Sm} (h : Periodic G r γ)
    (h' : Periodic G r μ) : γ = μ :=
  centeredGaussianSm_ext (h.2.1.comp_right euclid) (h'.2.1.comp_right euclid)
    (fun x => h.2.2.1 (euclid x)) (fun x => h'.2.2.1 (euclid x))
    (fun x y => (h.2.2.2.1 (euclid x) (euclid y)).trans (h'.2.2.2.1 _ _).symm)

theorem Periodic.dirac (L : ℕ) (ε : ℝ) (C : Sm) (r : ℝ) :
    Periodic (bandOf L ε 0 C C) r (Measure.dirac 0) := by
  let _ := sm_singletons
  have hzero (x : R3) : eval (bandOf L ε 0 C C) x = 0 := by
    change eval C x - ((L:ℝ)^0)^(-(2*dim ε)) * eval C (((L:ℝ)^0)⁻¹ • x) = 0
    simp
  refine ⟨inferInstance,⟨fun I => ⟨?_⟩⟩,fun x => ?_,fun x y => ?_,?_⟩
  · have hm : Measurable (fun ω : Sm => I.restrict (fun x => eval ω x)) :=
      measurable_pi_lambda _ fun i => Volume.eval_meas i.val
    rw [Measure.map_dirac' hm]
    infer_instance
  · rw [integral_dirac]; rfl
  · simp only [integral_dirac,hzero,tsum_zero]
    exact zero_mul _
  · rw [ae_dirac_eq]; exact fun _ _ => rfl

namespace Mix
variable {L n m : ℕ} {ε r : ℝ} {C D E : Sm} {γ μ : Measure Sm}

lemma dilation_pos (hl : 1 ≤ L) (n : ℕ) : 0 < (L:ℝ)^n :=
  pow_pos (by exact_mod_cast hl) _

lemma eval_band (L n : ℕ) (ε : ℝ) (C D : Sm) (x : R3) :
    eval (bandOf L ε n C D) x =
      eval C x - ((L:ℝ)^n)^(-(2*dim ε)) * eval D (((L:ℝ)^n)⁻¹ • x) := rfl

lemma telescope (hl : 1 ≤ L) (ε : ℝ) (n m : ℕ) (C D E : Sm) (x : R3) :
    eval (bandOf L ε (n+m) C E) x = (((L:ℝ)^n)^(-dim ε))^2 *
      eval (bandOf L ε m D E) (((L:ℝ)^n)⁻¹ • x) + eval (bandOf L ε n C D) x := by
  have hn := dilation_pos hl n
  have hm := dilation_pos hl m
  rw [eval_band,eval_band,eval_band,pow_add,Real.mul_rpow hn.le hm.le,mul_inv,smul_smul,
    mul_comm (((L:ℝ)^m)⁻¹),← Real.rpow_mul_natCast hn.le,
    show -dim ε * ↑(2:ℕ) = -(2*dim ε) by push_cast; ring]
  ring

lemma scale_image {s : ℝ} (hs : 0 < s) (r : ℝ) (x : R3) (z : Volume.Grid) :
    s⁻¹ • (x + shift (r*s) z) = s⁻¹ • x + shift r z := by
  rw [smul_add,shift,shift,smul_smul,mul_comm r s,inv_mul_cancel_left₀ hs.ne']

lemma finite_sum {G : Sm} (hc : CompactPath G) (hr : 0 < r) (x : R3) :
    Summable (fun z : Volume.Grid => eval G (x + shift r z)) := by
  obtain ⟨S,hS⟩ := DCutoff.finite_images hr hc x.ofLp
  exact summable_of_ne_finset_zero (s := S)
    (fun z hz => hS z hz _ (Metric.mem_ball_self zero_lt_one))

lemma joined_cov (hl : 1 ≤ L) (hr : 0 < r) (hc : CompactPath (bandOf L ε n C D))
    (hd : CompactPath (bandOf L ε m D E))
    (hg : Periodic (bandOf L ε n C D) (r*((L:ℝ)^n)) γ)
    (hu : Periodic (bandOf L ε m D E) r μ) (x y : R3) :
    (∑' z : Volume.Grid, eval (bandOf L ε (n+m) C E) (x-y + shift (r*((L:ℝ)^n)) z)) =
      (((L:ℝ)^n)^(-dim ε))^2 *
        (∫ φ, eval φ (((L:ℝ)^n)⁻¹ • x) * eval φ (((L:ℝ)^n)⁻¹ • y) ∂μ) +
        ∫ ζ, eval ζ x * eval ζ y ∂γ := by
  have hn := dilation_pos hl n
  rw [hu.2.2.2.1,hg.2.2.2.1,← tsum_mul_left,
    ← ((finite_sum hd hr _).mul_left _).tsum_add (finite_sum hc (mul_pos hr hn) _)]
  exact tsum_congr fun z => by rw [telescope hl ε n m C D E,scale_image hn,smul_sub]

end Mix
end
end ConformalQFT.Lattice.Bridge
