import ConformalQFT.RadialGapInterpolation

/-! An interpolation error uniform over a ball of real source tests.
Only the second moment of the inner random variable is used. -/
namespace ConformalQFT.Radial.Interpolation
open MeasureTheory Filter Topology ConformalPhi4 Finset
open Abstract (lap HasExp)
open Limit (BoundedTest)
noncomputable section
set_option maxHeartbeats 1800000
variable {ν : Law} {n p : ℕ} {u : Fin n → Test} {f g : Test} {Y : Config → ℝ}
    {h R M : ℝ}

def integrand (Y : Config → ℝ) (u : Fin n → Test) (g : Test) (φ : Config) :=
  Y φ * poly u φ * Real.exp (φ g)

def pairing (ν : Law) (Y : Config → ℝ) (u : Fin n → Test) (g : Test) :=
  ∫ φ, integrand Y u g φ ∂ν

lemma scale_bound (hg : BoundedTest R M g) (c : ℝ) :
    BoundedTest R (|c| * M) (c • g) := by
  refine ⟨closure_minimal (fun x hx => hg.1 (subset_tsupport g fun h =>
    hx (by simp [h]))) Metric.isClosed_closedBall,mul_nonneg (abs_nonneg _) hg.2.1,fun a ha x => ?_⟩
  rw [show Limit.raw (c • g) = c • Limit.raw g from rfl,map_smul]
  change |c * _| ≤ _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hg.2.2 _ ha x) (abs_nonneg _)

lemma line_bound (hf : HasCompactSupport f) (R M : ℝ) (hM : 0 ≤ M) :
    ∃ R' M' : ℝ, 0 ≤ M' ∧ ∀ g : Test, BoundedTest R M g →
      ∀ a : ℝ, |a| ≤ 2 → BoundedTest R' M' (g+a • f) := by
  have hc : HasCompactSupport ((2:ℝ) • f : Test) :=
    HasCompactSupport.smul_left (f := fun _ => (2:ℝ)) hf
  obtain ⟨r,m,hm⟩ := Limit.boundedTest_of_compact hc
  refine ⟨max R r,M+m,add_nonneg hM hm.2.1,fun g hg a ha => ?_⟩
  simpa only [smul_smul,div_mul_cancel₀ a (by norm_num : (2:ℝ) ≠ 0)] using
    Limit.bounded_line hg hm (a := a/2) (by rw [abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]; linarith)

lemma integrand_bound (he : HasExp ν) (hb : Limit.LapBound ν) (hu : Compact u)
    (R M : ℝ) (hM : 0 ≤ M) :
    ∃ C ≥ (0:ℝ), ∀ (Y : Config → ℝ), Continuous Y →
      Integrable (fun φ => Y φ^2) ν → ∀ g, BoundedTest R M g →
        Integrable (integrand Y u g) ν ∧
        (∫ φ, |integrand Y u g φ| ∂ν) ≤ (∫ φ, Y φ^2 ∂ν) + C := by
  let w := Fin.append u u
  let v := Fin.append w w
  have hv := poly_int he ((hu.append hu).append (hu.append hu))
  obtain ⟨B,hB⟩ := hb R (|(4:ℝ)| * M) (by positivity)
  refine ⟨|∫ φ, poly v φ ∂ν| + |B|,by positivity,fun Y hY hi g hg => ?_⟩
  have h₄ := scale_bound hg 4
  have ha := he _ h₄.compact
  have hl (φ : Config) :
      |integrand Y u g φ| ≤ Y φ^2 + (poly v φ + Real.exp (φ ((4:ℝ) • g))) := by
    have ht : Real.exp (φ ((4:ℝ) • g)) = Real.exp (φ g)^4 := by
      rw [map_smul,smul_eq_mul,← Real.exp_nat_mul]; norm_num
    rw [integrand,abs_mul,abs_mul,Real.abs_exp,ht]
    have ha := two_mul_le_add_sq |Y φ| (|poly u φ| * Real.exp (φ g))
    have hh := two_mul_le_add_sq (poly u φ ^ 2) (Real.exp (φ g)^2)
    rw [mul_pow,sq_abs,sq_abs] at ha
    simp only [v,w,poly_append]
    nlinarith only [ha,hh,sq_nonneg (Y φ),sq_nonneg (poly u φ ^ 2),sq_nonneg (Real.exp (φ g)^2)]
  have hc : Continuous (integrand Y u g) :=
    (hY.mul (continuous_poly u)).mul (FieldBorel.cont_ev g).rexp
  have hi' := hi.add (hv.add ha)
  have h := hi'.mono' hc.aestronglyMeasurable (ae_of_all _ fun φ =>
    (Real.norm_eq_abs _).trans_le (hl φ))
  refine ⟨h,(integral_mono h.abs hi' hl).trans ?_⟩
  rw [integral_add' hi (hv.add ha),integral_add' hv ha]
  exact add_le_add le_rfl (add_le_add (le_abs_self _) ((hB _ h₄).2.trans (le_abs_self _)))

lemma integrand_int (he : HasExp ν) (hb : Limit.LapBound ν) (hu : Compact u)
    (hY : Continuous Y) (hi : Integrable (fun φ => Y φ^2) ν) (hg : HasCompactSupport g) :
    Integrable (integrand Y u g) ν := by
  obtain ⟨R,M,hm⟩ := Limit.boundedTest_of_compact hg
  obtain ⟨_,_,h⟩ := integrand_bound he hb hu R M hm.2.1
  exact (h Y hY hi _ hm).1

lemma approximation_at (hp : 1 < p) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (Y : Config → ℝ) (u : Fin (n+1) → Test) (g : Test) (φ : Config) :
    let F := fun a => integrand Y (fun i : Fin n => u i.succ) (g + a • u 0) φ
    |(∑ i ∈ range p, coeff p i * F (node p i * h)) - h * integrand Y u g φ| ≤
      (total p * p.factorial * h^p) * (|F (2:ℝ)| + |F (-2:ℝ)|) := by
  intro F
  let X := integrand Y (fun i : Fin n => u i.succ) g φ
  let x := φ (u 0)
  have hv (a : ℝ) : F a = X * Real.exp (a*x) := by
    simp only [F,X,x,integrand,map_add,map_smul,smul_eq_mul,Real.exp_add,mul_assoc]
  have hu : integrand Y u g φ = X * x := by
    simp only [X,x,integrand,poly,Fin.prod_univ_succ]
    ring
  have ha : Real.exp (2*|x|) ≤ Real.exp (2*x) + Real.exp (-2*x) := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [abs_of_nonpos hx,mul_neg,← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
  simp_rw [hv,hu,mul_left_comm (coeff p _) X,← mul_sum,mul_left_comm h X,← mul_sub,abs_mul,
    Real.abs_exp]
  have ht : 0 ≤ total p := sum_nonneg fun _ _ => abs_nonneg _
  refine (mul_le_mul_of_nonneg_left (approximation hp hh hh' x) (abs_nonneg X)).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _))
      (pow_nonneg hh p)) ht) (abs_nonneg X)).trans_eq (by ring)

theorem integral_error (he : HasExp ν) (hb : Limit.LapBound ν) {u : Fin (n+1) → Test}
    (hu : Compact u) (hp : 1 < p) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hY : Continuous Y) (hi : Integrable (fun φ => Y φ^2) ν) (hg : HasCompactSupport g) :
    let v := fun i : Fin n => u i.succ
    let F := fun a : ℝ => integrand Y v (g + a • u 0)
    |(∑ i ∈ range p, coeff p i * pairing ν Y v (g + (node p i*h) • u 0)) - h * pairing ν Y u g| ≤
      (total p * p.factorial * h^p) *
        ((∫ φ, |F 2 φ| ∂ν) + (∫ φ, |F (-2) φ| ∂ν)) := by
  intro v F
  have hF (a) : Integrable (F a) ν :=
    integrand_int he hb (u := v) (fun i => hu _) hY hi (Limit.line_cs hg (hu 0) a)
  have hx := integrand_int he hb hu hY hi hg
  let G := fun i φ => coeff p i * F (node p i*h) φ
  have hG (i) (_ : i ∈ range p) : Integrable (G i) ν := (hF _).const_mul _
  have hsum : ∑ i ∈ range p, coeff p i * pairing ν Y v (g + (node p i*h) • u 0) =
      ∫ φ, ∑ i ∈ range p, G i φ ∂ν := by
    rw [integral_finsetSum _ hG]
    exact sum_congr rfl fun i _ => (integral_const_mul _ _).symm
  rw [hsum,pairing,← integral_const_mul,← integral_sub (integrable_finsetSum _ hG) (hx.const_mul h),
    ← Real.norm_eq_abs,← integral_add (hF 2).abs (hF (-2)).abs,← integral_const_mul]
  exact norm_integral_le_of_norm_le (((hF 2).abs.add (hF (-2)).abs).const_mul _)
    (ae_of_all _ fun φ => (Real.norm_eq_abs _).trans_le (approximation_at hp hh hh' Y u g φ))

end
end ConformalQFT.Radial.Interpolation
