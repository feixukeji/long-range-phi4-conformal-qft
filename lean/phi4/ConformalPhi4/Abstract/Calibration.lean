import ConformalPhi4.Abstract.Spatial
open MeasureTheory Filter Topology
open scoped SchwartzMap RealInnerProductSpace
noncomputable section
namespace ConformalPhi4.Abstract
set_option maxHeartbeats 800000


inductive Column where
  | odd | quadratic | quartic

def Column.index : Column → ℕ
  | .odd => 1
  | .quadratic => 2
  | .quartic => 4

def Column.gaussian (δ t : ℝ) : Column → ℝ
  | .odd => t
  | .quadratic => t^2
  | .quartic => t^4 - 6*δ*t^2

def Column.weight (t : ℝ) : Column → ℝ
  | .odd => t
  | .quadratic => 1
  | .quartic => 1

lemma WickProbe.error {ε C δ : ℝ} {H : ℕ → R3 → ℝ} {W : ℕ → ℕ → R3 → ℝ}
    (h : WickProbe ε C δ H W) (j : Column) (n : ℕ) (x : R3) :
    |W j.index n x - j.gaussian δ (H n x)| ≤ C*ε^(1/4:ℝ)*Real.exp (-‖x‖/C) := by
  cases j
  · exact h.first n x
  · exact h.second n x
  · exact h.fourth n x

/-- Fixed-depth probe with its Gaussian comparison, before integrating the
pointwise errors. The positive scale is one for point probes; for a bulk
probe it converts from box units to the physical mass. -/
structure Sample (j : Column) (ε : ℝ) (a : ℕ → ℝ) (margin : ℝ) where
  C : ℝ
  M : ℝ
  δ : ℝ
  scale : ℝ
  extra : ℝ
  H : ℕ → R3 → ℝ
  W : ℕ → ℕ → R3 → ℝ
  cp : 1 < C
  sp : 0 < scale
  wick : WickProbe ε C δ H W
  weight : ∀ n x, |j.weight (H n x)| ≤ M
  actual : ∀ n, Integrable (fun x => j.weight (H n x) * W j.index n x)
  gaussian : ∀ n, Integrable (fun x => j.weight (H n x) * j.gaussian δ (H n x))
  identify : ∀ n, |a n - scale * ∫ x, j.weight (H n x) * W j.index n x| ≤ extra
  shell : ∀ n, margin + extra + scale * (M * (C*ε^(1/4:ℝ)) *
      ∫ x : R3, Real.exp (-‖x‖/C)) ≤
    scale * ∫ x, j.weight (H n x) * j.gaussian δ (H n x)

/-- The exponential tail is integrable independently of the observation point. -/
theorem integrable_tail {C : ℝ} (hc : 1 < C) :
    Integrable (fun x : R3 => Real.exp (-‖x‖/C)) := by
  obtain ⟨A,_,H⟩ := reach_power hc (by norm_num : (0:ℝ) < 4)
  have h : Integrable (fun x : R3 => (1+‖x‖)^(-(4:ℝ))) :=
    integrable_one_add_norm (by norm_num)
  refine (h.const_mul A).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,Real.abs_exp]
  have h' := H ‖x‖ (norm_nonneg _) 0
  rw [reach,pow_zero,div_one,pow_zero,mul_one,
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)] at h'
  refine le_trans (Real.exp_le_exp.mpr ?_) h'
  have hC := zero_lt_one.trans hc
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  field_simp
  nlinarith [norm_nonneg x]

namespace Sample
variable {j : Column} {ε margin : ℝ} {a : ℕ → ℝ} (u : Sample j ε a margin)
theorem error (n : ℕ) :
    |(∫ x, j.weight (u.H n x) * u.W j.index n x) -
      ∫ x, j.weight (u.H n x) * j.gaussian u.δ (u.H n x)| ≤
      u.M * (u.C*ε^(1/4:ℝ)) * ∫ x : R3, Real.exp (-‖x‖/u.C) := by
  rw [← integral_sub (u.actual n) (u.gaussian n),← Real.norm_eq_abs,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_tail u.cp).const_mul _)
    (Eventually.of_forall fun x => ?_)
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,mul_assoc u.M]
  exact mul_le_mul (u.weight n x) (u.wick.error j n x) (abs_nonneg _)
    ((abs_nonneg _).trans (u.weight n x))

include u in
lemma lower (i : ℕ) : margin ≤ |a i| := by
  have H := mul_le_mul_of_nonneg_left (abs_le.mp (u.error i)).1 u.sp.le
  linarith only [H,u.shell i,(abs_le.mp (u.identify i)).1,le_abs_self (a i)]
end Sample

def Reading (j : Column) (ε : ℝ) (a : ℕ → ℝ) (margin : ℝ) : Prop :=
  Nonempty (Sample j ε a margin)

lemma Reading.lower {j : Column} {ε : ℝ} {a : ℕ → ℝ} {margin : ℝ}
    (h : Reading j ε a margin) (i : ℕ) : margin ≤ |a i| :=
  h.elim fun u => u.lower i
end ConformalPhi4.Abstract
