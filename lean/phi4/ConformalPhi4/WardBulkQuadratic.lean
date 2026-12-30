import ConformalPhi4.WardBulkScalar

/-! Restoring the explicit quadratic terms in the two couplings.
The displacement in the quartic coordinate is measured from the
autonomous reference value. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.RG
noncomputable section
open Tiling Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {s : RG} {X : Finset Blk}
variable {u : s.Point} {x y : s.Tangent} {z t : ℂ} (hu : s.size u ≤ 1/4)
  (hx : z ∈ lineDisk (4*‖x‖)) (hy : t ∈ lineDisk (4*‖y‖))
variable {D K C : ℝ} (J : s.Shell) (B : s.Budget J.av D K C)

variable (h₁ : ‖x‖ ≤ 1/8) (h₂ : ‖y‖ ≤ 1/8) (hn : x ≠ 0) (hn' : y ≠ 0)

theorem square_correction {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × ℝ × V → ℂ} {df : (ℝ × ℝ × V) →L[ℝ] ℂ} {a b M : ℝ}
    (hf : DAt f df) (hd : ∀ x, ‖df x‖ ≤ M*‖x‖) (ha : 0 < a) (c : ℝ) :
    ∃ d : DMap (ℝ × ℝ × V) ℝ,
      DAt (fun x => (f x).re - c * (b + a*x.2.1)^2) d ∧
        ∀ x, |d x| ≤ (M + 2* |c| * |b| * a) * ‖x‖ := by
  let p : (ℝ × ℝ × V) →L[ℝ] ℝ :=
    a • ((ContinuousLinearMap.fst ℝ ℝ V).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × V)))
  have hp : HasFDerivAt (fun x => b + a*x.2.1) p 0 := p.hasFDerivAt.const_add b
  have h₁ := (hp.mul hp).const_mul c
  have h₂ := (Complex.reCLM.hasFDerivAt.comp 0 hf).sub h₁
  simp only [Prod.snd_zero,Prod.fst_zero,mul_zero,add_zero] at h₂
  refine ⟨Complex.reCLM.comp df - c • (b • p + b • p),?_,?_⟩
  · simp only [DAt,pow_two]; exact h₂
  intro x
  have ht : |x.2.1| ≤ ‖x‖ := (norm_fst_le x.2).trans (norm_snd_le x)
  change |(df x).re - c * (b * (a*x.2.1) + b * (a*x.2.1))| ≤ _
  rw [add_mul M]
  refine (abs_sub _ _).trans (add_le_add ((Complex.abs_re_le_norm _).trans (hd x)) ?_)
  rw [← two_mul]
  simp only [abs_mul,abs_of_pos ha,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [show 2* |c| * |b| * a*‖x‖ = |c| * (2*(|b| * (a*‖x‖))) by ring]
  gcongr

namespace Shell
include hu B in
theorem physical_scalars :
    ∃ dg dm : DMap s.Tangent ℝ,
      DAt (fun x => J.flow.xi (s.vary u x)) dg ∧
      DAt (fun x => J.flow.rho (s.vary u x)) dm ∧
      (∀ x, |dg x| ≤ 4*K*s.r*‖x‖) ∧
      ∀ x, |dm x| ≤ C*s.ε^(5/2:ℝ)*‖x‖ := by
  obtain ⟨g,m,hg,hm,bg,bm⟩ := scalar_derivatives hu J B
  obtain ⟨dg,h₁,b₁⟩ := square_correction (b := u.1) hg bg s.ap (s.q^2*J.av)
  obtain ⟨dm,h₂,b₂⟩ := square_correction (b := s.gbar + u.1) hm bm s.ap (s.q^2*J.bv)
  have ha := s.ap
  have hd := (abs_nonneg _).trans B.ref
  have hq := s.quartic_size B.box (hu.trans (by norm_num))
  refine ⟨dg,dm,?_,?_,fun x => (b₁ x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)),
    fun x => (b₂ x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  · simp_rw [J.autonomous_xi B]
    exact h₁
  · simp_rw [J.rho_eq,show ∀ x, s.gbar + (s.vary u x).1 = (s.gbar + u.1) + s.a*x.2.1
      from fun _ => (add_assoc _ _ _).symm]
    exact h₂
  · rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    have h := mul_le_mul B.ref hq.1 (abs_nonneg _) hd
    linarith only [B.xsmall,mul_le_mul_of_nonneg_left h
      (by positivity : 0 ≤ 2*s.q^2*s.a),mul_nonneg (sq_nonneg s.q) (mul_nonneg hd (sq_nonneg s.a))]
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  have h := mul_le_mul ((J.coefficients B.box).2.trans B.massCoef) hq.2.2 (abs_nonneg _) hd
  have h' := B.lip
  unfold sqLip at h'
  have hp := s.gp
  have h₀ : 0 ≤ s.gMax := by unfold gMax; positivity
  linarith only [h',mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*s.q^2*s.a),
    mul_nonneg (sq_nonneg s.q) (mul_nonneg hd (mul_nonneg ha.le h₀))]

end Shell
end
end ConformalPhi4.BMS.RG
