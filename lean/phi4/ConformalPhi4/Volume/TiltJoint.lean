import ConformalPhi4.Volume.TiltScalar

/-! Joint Gaussianity with an arbitrary finite-dimensional projection. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Classical
open private limit_gaussian from ConformalPhi4.Volume.Moment

variable {D : DCutoff} {Δ : ℝ} {L M q : ℕ} {γ : Measure Sm} {j : E3 → ℝ}

def points (I : Finset E3) (φ : Sm) : I → ℝ := fun x => (φ:E3 → ℝ) x

lemma points_meas (I : Finset E3) : Measurable (points I) :=
  measurable_pi_lambda _ fun _ => ev_meas_at _

lemma sample_joint (hg : IsGaussianProcess (fun (x : E3) (ζ : Sm) => (ζ : E3 → ℝ) x) γ)
    (S : Finset E3) (w : E3 → ℝ) (I : Finset E3) (p : StrongDual ℝ (I → ℝ)) (t : ℝ) :
    HasGaussianLaw (sample S w + fun φ => t * p (points I φ)) γ := by
  let J := S ∪ I
  let f : (J → ℝ) →L[ℝ] ℝ := ∑ i : S, w i •
    (ContinuousLinearMap.proj (⟨i.val,mem_union_left _ i.property⟩ : J))
  let g : (J → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun i : I =>
    ContinuousLinearMap.proj (⟨i.val,mem_union_right _ i.property⟩ : J)
  have he : sample S w + (fun φ => t * p (points I φ)) =
      fun φ => (f + t • p.comp g) (points J φ) := by
    funext φ
    change sample S w φ + t * p (points I φ) = f (points J φ) + t * p (points I φ)
    congr 1
    rw [sample,← Finset.sum_coe_sort S (fun i => w i * (φ:E3 → ℝ) i)]
    simp only [f,_root_.sum_apply,_root_.smul_apply,ContinuousLinearMap.proj_apply,
      smul_eq_mul,points]
  rw [he]
  exact (hg.hasGaussianLaw J).map_fun _

lemma variance_double {X Y : Sm → ℝ} [IsProbabilityMeasure γ]
    (h₁ : MemLp X 2 γ) (h₂ : MemLp Y 2 γ) :
    Var[X + Y;γ] ≤ 2*Var[X;γ] + 2*Var[Y;γ] := by
  have hh := variance_nonneg (X+ -Y) γ
  rw [variance_add h₁ h₂.neg,covariance_neg_right,variance_neg] at hh
  rw [variance_add h₁ h₂]; linarith

lemma points_centered (h : D.Gaussian Δ L M q γ)
    (I : Finset E3) (p : StrongDual ℝ (I → ℝ)) :
    ∫ φ, p (points I φ) ∂γ = 0 := by
  have := h.1
  have hg : HasGaussianLaw (points I) γ := (h.2.1.comp_right euclid).hasGaussianLaw I
  rw [p.integral_comp_comm hg.integrable]
  suffices (∫ φ, points I φ ∂γ) = 0 by rw [this,map_zero]
  funext i
  exact ((ContinuousLinearMap.proj i : StrongDual ℝ (I → ℝ)).integral_comp_comm
    hg.integrable).symm.trans (h.2.2.1 (euclid i))

theorem smear_joint (hL : 1 ≤ L) (h : D.Gaussian Δ L M q γ) (hj : Ward1.BC j)
    (I : Finset E3) (p : StrongDual ℝ (I → ℝ)) (t : ℝ) :
    HasGaussianLaw (smearSource j + fun φ => t * p (points I φ)) γ := by
  have := h.1
  let c := D.P Δ ((L:ℝ)^M)⁻¹ 1 0
  have hc : 0 ≤ c := by unfold c; rw [← diagonal hL h 0]; exact integral_nonneg fun _ => sq_nonneg _
  have hg : IsGaussianProcess (fun (x : E3) (ζ : Sm) => (ζ : E3 → ℝ) x) γ :=
    h.2.1.comp_right DCutoff.euclid
  have hz (x : E3) : ∫ ζ, (ζ : E3 → ℝ) x ∂γ = 0 := h.2.2.1 (DCutoff.euclid x)
  have hi (x : E3) := (hg.hasGaussianLaw_eval x).memLp_two
  have hb (x y : E3) : |∫ ζ, (ζ : E3 → ℝ) x * (ζ : E3 → ℝ) y ∂γ| ≤ c := by
    refine abs_integral_le_integral_abs.trans ?_
    refine le_trans (b := ∫ ζ, (((ζ : E3 → ℝ) x)^2 + ((ζ : E3 → ℝ) y)^2)/2 ∂γ) ?_ ?_
    · refine integral_mono ((hi x).integrable_mul (hi y)).abs
        (((hi x).integrable_sq.add (hi y).integrable_sq).div_const _) fun ζ => ?_
      dsimp only
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ((ζ : E3 → ℝ) x + (ζ : E3 → ℝ) y),
        sq_nonneg ((ζ : E3 → ℝ) x - (ζ : E3 → ℝ) y)]
    · erw [integral_div,integral_add (hi x).integrable_sq (hi y).integrable_sq,
        diagonal hL h,diagonal hL h]; unfold c; exact le_of_eq (by ring)
  obtain ⟨S,w,hw,ht⟩ := exists_samples hj
  have hs (n) : HasGaussianLaw (sample (S n) (w n)) γ := (hg.smul (w n)).hasGaussianLaw_fun_sum
  have h₀ (n) : ∫ ζ, sample (S n) (w n) ζ ∂γ = 0 := by
    unfold sample
    rw [integral_finsetSum _ (fun x _ => (hg.hasGaussianLaw_eval x).integrable.const_mul _)]
    exact sum_eq_zero fun x _ => by rw [integral_const_mul,hz,mul_zero]
  let V := fun φ => t * p (points I φ)
  have hv : MemLp V 2 γ := ((hg.hasGaussianLaw I).map_fun p).memLp_two.const_mul t
  have hm : Measurable V := (p.continuous.measurable.comp (points_meas I)).const_mul t
  have hV : ∫ φ, V φ ∂γ = 0 := by
    unfold V; rw [integral_const_mul,points_centered h,mul_zero]
  refine (limit_gaussian (Y := fun n => sample (S n) (w n) + V)
    (B := 2*(c*(mass j)^2)+2*Var[V;γ])
    (fun n => (Finset.measurable_sum _ fun _ _ => (ev_meas_at _).const_mul _).add hm)
    (fun n => sample_joint hg _ _ I p t) ?_ ?_ (fun φ => (ht φ).add_const _)).1
  · intro n
    simp only [Pi.add_apply,integral_add (hs n).integrable (hv.integrable (by norm_num)),h₀,hV,add_zero]
  intro n
  refine (variance_double (hs n).memLp_two hv).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two) le_rfl)
  refine le_trans (b := c * (∑ x ∈ S n, |w n x|)^2) ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (hw n) _) hc)
  have hmul (x y : E3) : Integrable (fun ζ : Sm =>
      w n x * (ζ : E3 → ℝ) x * (w n y * (ζ : E3 → ℝ) y)) γ :=
    ((hi x).const_mul _).integrable_mul ((hi y).const_mul _)
  rw [variance_eq_integral (hs n).aemeasurable,h₀]
  simp only [sub_zero,sample,pow_two,sum_mul]
  simp only [mul_sum]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hmul x y)]
  refine sum_le_sum fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => hmul x y)]
  refine sum_le_sum fun y _ => ?_
  simp_rw [mul_mul_mul_comm (w n x) _ (w n y),integral_const_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,mul_comm c]
  exact mul_le_mul_of_nonneg_left (hb _ _) (by positivity)



end
end ConformalPhi4.Volume
