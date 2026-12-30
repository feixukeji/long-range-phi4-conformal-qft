import ConformalQFT.TwistGainBasic

/-! Stability with an enlarged range for the quadratic coupling.
Changing the field amplitude by `R⁻¹` changes the quartic and quadratic
coefficients by `R⁴` and `R²`. The fourth power condition on the radius
is unchanged. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Gain
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open scoped ENNReal ContDiff
open private quartic_nonneg from ConformalQFT.MeshPointwise
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {Z : Finset Blk} {M : ℕ} {A R b x h : ℝ} {g m : ℂ}
private lemma six : 2 ≤ 6 := by decide
local notation "V" => BMS.Field 6 six Z

def radiusCap (hA : 1 ≤ A) := (stable_radius 9 A hA).choose
def couplingCap (hA : 1 ≤ A) := (stable_radius 9 A hA).choose_spec.2.choose
lemma radiusCap_pos (hA : 1 ≤ A) : 0 < radiusCap hA := (stable_radius 9 A hA).choose_spec.1
lemma couplingCap_pos (hA : 1 ≤ A) : 0 < couplingCap hA :=
  (stable_radius 9 A hA).choose_spec.2.choose_spec.1

private lemma amplitude (hM : Odd M) (I : Finset Site) (hR : 0 < R)
    (g m : ℂ) (b : ℝ) (φ : V) :
    meshPotential M I ((R:ℂ)^4*g) ((R:ℂ)^2*m) (b/R^2) (R⁻¹ • φ) =
      meshPotential M I g m b φ := by
  have hr : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  refine sum_congr rfl fun z _ => congrArg (· / (M:ℂ)^3) (sum_congr rfl fun i hi => ?_)
  rw [sampleValue_smul hM _ _ _ (mem_sdiff.mp hi).1]
  unfold onsite wick4 wick2
  push_cast
  field_simp

private lemma amplitude_quartic (hM : Odd M) (I : Finset Site) (hR : 0 < R) (φ : V) :
    R^4 * quartic M I (R⁻¹ • φ) = quartic M I φ := by
  unfold quartic
  rw [Finset.mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_div_assoc,Finset.mul_sum]
  refine congrArg (· / (M:ℝ)^3) (sum_congr rfl fun i hi => ?_)
  change R^4 * sampleValue M (R⁻¹ • φ) z i ^ 4 = sampleValue M φ z i ^ 4
  rw [sampleValue_smul hM _ _ _ (mem_sdiff.mp hi).1,← mul_pow,mul_inv_cancel_left₀ hR.ne']

lemma stable_line (hA : 1 ≤ A) (hM : Odd M) (I : Finset Site) (hR : 1 ≤ R)
    (hx : 0 < x) (hsmall : x*R^4 ≤ couplingCap hA)
    (hgr : x/2 ≤ g.re) (hg : ‖g‖ ≤ 3*x) (hm : ‖m‖ ≤ x*R^2) (hb : |b| ≤ A)
    (hh : 0 < h) (hw : x*h^4 ≤ (radiusCap hA)^4)
    (φ f : V) (hf : directionNorm 6 six Z f ≤ h) :
    let U := fun t : ℝ => Complex.exp (-meshPotential M I g m b (φ + t • f))
    ContDiff ℝ 9 U ∧ Jn 9 U 0 ≤ 2^Z.card * Real.exp (-(x/4)*quartic M I φ) := by
  intro U
  have hp := zero_lt_one.trans_le hR
  let g' := (R:ℂ)^4*g
  let m' := (R:ℂ)^2*m
  let P (v : V) := Complex.exp (-meshPotential M I g' m' (b/R^2) v)
  have hP : ContDiff ℝ 9 P :=
    (contDiff_infty.mp (potential_smooth hM (by decide : 4 ≤ 6) I g' m' (b/R^2)) 9).neg.cexp
  have he : U = fun t : ℝ => P (R⁻¹ • φ + t • (R⁻¹ • f)) := by
    funext t
    rw [smul_comm t R⁻¹,← smul_add]
    unfold P U g' m'
    rw [amplitude hM I hp]
  rw [he]
  refine ⟨hP.comp (contDiff_const.add (contDiff_id.smul contDiff_const)),?_⟩
  have hf' : directionNorm 6 (by decide) Z (R⁻¹ • f) ≤ h/R := by
    rw [map_smul_eq_mul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hf (by positivity)
  have h₁ : x * R^4 / 2 ≤ g'.re := by
    rw [show g' = ((R^4:ℝ):ℂ)*g by simp [g'],Complex.re_ofReal_mul]
    linarith only [mul_le_mul_of_nonneg_left hgr (by positivity : 0 ≤ R^4)]
  have h₂ : ‖g'‖ ≤ 3*(x*R^4) := by
    unfold g'
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ R^4)).trans_eq (by ring)
  have h₃ : ‖m'‖ ≤ x*R^4 := by
    unfold m'
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ R^2)).trans_eq (by ring)
  have h₄ : |b/R^2| ≤ A := by
    rw [abs_div,abs_of_nonneg (sq_nonneg R)]
    exact (div_le_self (abs_nonneg b) (one_le_pow₀ hR)).trans hb
  have h₅ : x*R^4*(h/R)^4 ≤ (radiusCap hA)^4 := by
    rw [div_pow,mul_assoc,mul_div_cancel₀ _ (by positivity)]
    exact hw
  have hJ := (diagonalJet_le_activityJet _ (div_pos hh hp) hP (R⁻¹ • φ) _ hf'
    (n := 9) le_rfl).trans ((stable_radius 9 A hA).choose_spec.2.choose_spec.2
      (by decide : 4 ≤ 6) hM I g' m' (b/R^2) (x*R^4) (h/R) (by positivity)
      hsmall h₁ h₂ h₃ h₄ (div_pos hh hp) h₅ _)
  refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hJ).trans ?_
  rw [show -(x * R^4/4) * quartic M I (R⁻¹ • φ) = -(x/4) * quartic M I φ by
    rw [← amplitude_quartic hM I hp φ]; ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (card_filter_le ..))
    (Real.exp_pos _).le

lemma decay_one (hx : 0 < x) (M : ℕ) (I : Finset Site) (φ : V) :
    Real.exp (-(x/4)*quartic M I φ) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
    (quartic_nonneg M I φ))

end
end ConformalQFT.Lattice.Mesh.Quotient.Gain
