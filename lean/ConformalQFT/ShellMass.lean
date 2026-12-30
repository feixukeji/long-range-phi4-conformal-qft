import ConformalQFT.Kinetic
import ConformalQFT.ShellPeriod
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The spectral angle and mass change of variables for the lattice
shells. The Stieltjes normalization is given by its defining integral. -/
open MeasureTheory Set Filter Topology
open scoped Real SchwartzMap
namespace ConformalQFT.Lattice.Shell
open ConformalPhi4
noncomputable section
set_option maxHeartbeats 1200000

def angle (x : ℝ) := Real.arccos (1 - x/32)
def mass (η : ℝ) := 32 * (Real.cosh (η/4) - 1)
def slope (η : ℝ) := 8 * Real.sinh (η/4)
def freq (x : ℝ) (j : ℤ) := 4 * (angle x + 2*π*j)
def radius (x η : ℝ) (j : ℤ) := Real.sqrt ((freq x j)^2 + η^2)
def coeff (s : ℝ) := (∫ t in Ioi 0, Real.rpowIntegrand₀₁ (1-s) t 1)⁻¹
def density (s η : ℝ) := coeff s * (2*η) * mass η ^ (-s)
def slice (F : ℝ → ℝ) (ℓ x η : ℝ) := ∑' j : ℤ, (F (ℓ * radius x η j))^2
def band (F : ℝ → ℝ) (s ℓ x : ℝ) := ∫ η in Ioi 0, density s η * ℓ^2 * slice F ℓ x η
def multiplier (F : ℝ → ℝ) (s ℓ : ℝ) (p : R3) := band F s ℓ (symbol p)

lemma cos_angle {x : ℝ} (hx : x ∈ Icc (0:ℝ) 12) :
    Real.cos (angle x) = 1 - x/32 :=
  Real.cos_arccos (by linarith [hx.2]) (by linarith [hx.1])

lemma mass_pos {η : ℝ} (h : 0 < η) : 0 < mass η :=
  mul_pos (by norm_num) (sub_pos.mpr (Real.one_lt_cosh.mpr (by positivity)))

lemma mass_mono : MonotoneOn mass (Ioi 0) := by
  intro x hx y hy h
  have hh := Real.cosh_strictMonoOn.monotoneOn
    (show 0 ≤ x/4 from div_nonneg (le_of_lt hx) (by norm_num))
    (show 0 ≤ y/4 from div_nonneg (le_of_lt hy) (by norm_num))
    (div_le_div_of_nonneg_right h (by norm_num))
  unfold mass; linarith

lemma mass_image : mass '' Ioi 0 = Ioi 0 := by
  refine subset_antisymm (image_subset_iff.mpr fun _ h => mass_pos h) ?_
  intro x hx
  have hn : 1 < x/32 + 1 := by linarith [show 0 < x from hx]
  refine ⟨4*Real.arcosh (x/32 + 1),mul_pos (by norm_num) (Real.arcosh_pos hn),?_⟩
  rw [mass,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0),Real.cosh_arcosh hn.le]
  ring

lemma mass_deriv (η : ℝ) : HasDerivAt mass (slope η) η := by
  have hh := ((((hasDerivAt_id' η).div_const 4).cosh).sub_const 1).const_mul 32
  convert! hh using 1
  unfold slope; ring

lemma radius_pos (x : ℝ) {η : ℝ} (hη : 0 < η) (j : ℤ) : 0 < radius x η j :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hη))

lemma complement {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : 1-s ∈ Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr hs.2,sub_lt_self 1 hs.1⟩

lemma coeff_pos {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : 0 < coeff s :=
  inv_pos.mpr (Real.integral_rpowIntegrand₀₁_one_pos (complement hs))

lemma density_pos {s η : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hη : 0 < η) : 0 < density s η :=
  mul_pos (mul_pos (coeff_pos hs) (by positivity)) (Real.rpow_pos_of_pos (mass_pos hη) _)

lemma band_nonneg {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (F : ℝ → ℝ) (ℓ x : ℝ) :
    0 ≤ band F s ℓ x := by
  exact setIntegral_nonneg measurableSet_Ioi fun _ h =>
    mul_nonneg (mul_nonneg (density_pos hs h).le (sq_nonneg _)) (tsum_nonneg fun _ => sq_nonneg _)

lemma period_mass (s : ℝ) {x η : ℝ} (hx : x ∈ Icc (0:ℝ) 12) (hη : 0 < η) :
    HasSum (fun j => density s η / (radius x η j)^2)
      (slope η * (coeff s * ((mass η)^(-s) * (mass η + x)⁻¹))) := by
  have ht := (periodization (angle x) (by positivity : 0 < η/4)).mul_left
    (coeff s * mass η ^ (-s) / 4)
  have he : coeff s * mass η ^ (-s) / 4 *
      (Real.sinh (η/4) / (Real.cosh (η/4) - Real.cos (angle x))) =
      slope η * (coeff s * ((mass η)^(-s) * (mass η+x)⁻¹)) := by
    rw [cos_angle hx,show mass η + x = 32*(Real.cosh (η/4) - (1-x/32)) by unfold mass; ring,
      slope,mul_inv]
    ring
  rw [he] at ht
  refine ht.congr_fun fun j => ?_
  rw [radius,Real.sq_sqrt (by positivity),freq,periodTerm,density]
  rw [show (4*(angle x + 2*π*j))^2 + η^2 =
      16*((angle x + 2*π*j)^2 + (η/4)^2) by ring,div_eq_mul_inv,mul_inv]
  ring

lemma stieltjes {s x : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hx : 0 < x) :
    let f (t : ℝ) := coeff s * (t^(-s) * (t+x)⁻¹)
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi 0, f t) = x^(-s) := by
  intro f
  have he : EqOn (fun t => coeff s * Real.rpowIntegrand₀₁ (1-s) t x / x) f (Ioi 0) := by
    intro t ht
    dsimp only [f]
    rw [Real.rpowIntegrand₀₁_eq_pow_div (complement hs) (le_of_lt ht) hx.le,
       show 1-s-1 = -s by ring]
    have ht' : 0 < t := ht
    field_simp
  refine ⟨IntegrableOn.congr_fun (Integrable.div_const (Integrable.const_mul
    (Real.integrableOn_rpowIntegrand₀₁_Ioi (complement hs) hx.le) _) _) he measurableSet_Ioi,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he,integral_div,integral_const_mul,
    coeff,← Real.rpow_eq_const_mul_integral (complement hs) hx.le,← Real.rpow_sub_one hx.ne',
    show 1-s-1 = -s by ring]

theorem mass_integral {s x : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioc (0:ℝ) 12) :
    let K (η : ℝ) := ∑' j, density s η / (radius x η j)^2
    IntegrableOn K (Ioi 0) ∧ (∫ η in Ioi 0, K η) = x^(-s) := by
  intro K
  let f (t : ℝ) := coeff s * (t^(-s) * (t+x)⁻¹)
  have hd (η) (_ : η ∈ Ioi (0:ℝ)) := (mass_deriv η).hasDerivWithinAt (s := Ioi 0)
  have he : EqOn K (fun t => slope t • f (mass t)) (Ioi 0) := fun _ h =>
    (period_mass s (Ioc_subset_Icc_self hx) h).tsum_eq
  obtain ⟨hi,hv⟩ := stieltjes hs hx.1
  change IntegrableOn f _ at hi
  change (∫ t in Ioi 0, f t) = _ at hv
  rw [← mass_image,integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioi hd mass_mono] at hi
  rw [← mass_image,integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioi hd mass_mono] at hv
  exact ⟨hi.congr_fun he.symm measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi he).trans hv⟩

end
end ConformalQFT.Lattice.Shell
