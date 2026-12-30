import ConformalQFT.BridgeDifference
import ConformalQFT.BridgePeriod

/-! A change of the incoming covariance by a smooth compact correction.
Only the derivative integrals of the correction, and its size at the
origin and on the unit ball, enter the uniform constant. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory ProbabilityTheory Finset ConformalPhi4 Flow Flow.FC BMS Shell Mesh DCutoff
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6600
set_option Elab.async false

lemma gaussian_positive {G : Sm} {P : Measure Sm} {Γ : R3 → ℝ} (hp : Gaussian Γ P)
    (he : ∀ x, (G:E3 → ℝ) x = Γ (euclid x)) (S : Finset E3) (r : E3 → ℝ) :
    0 ≤ ∑ x ∈ S, ∑ y ∈ S, r x*r y*(G:E3 → ℝ) (x-y) := by
  have h (x) := (hp.2.1.hasGaussianLaw_eval x).memLp_two.const_mul (r x)
  have hi (x y) : Integrable (fun φ : Sm =>
      r x * (φ:E3 → ℝ) x * (r y * (φ:E3 → ℝ) y)) P := (h x).integrable_mul (h y)
  have hn : 0 ≤ ∫ φ, (∑ x ∈ S, r x * (φ:E3 → ℝ) x)^2 ∂P :=
    integral_nonneg (fun _ => sq_nonneg _)
  simp only [sq,sum_mul] at hn
  simp only [mul_sum] at hn
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y] at hn
  refine hn.trans_eq (sum_congr rfl fun x _ => ?_)
  rw [integral_finsetSum _ fun y _ => hi x y]
  refine sum_congr rfl fun y _ => ?_
  rw [he,← hp.2.2.2,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_mul_mul_comm ..)

lemma compact_derivative {v : Sm} {r : ℝ} (hv : ∀ x, r < euclideanLength x → (v:E3 → ℝ) x = 0)
    (a : MultiIndex) : Integrable (fun x => |(pa a v:E3 → ℝ) x|) := by
  refine Integrable.abs ((sm_cont _).integrable_of_hasCompactSupport ?_)
  rw [pa_wd]
  exact pw_cpt (HasCompactSupport.intro (isCompact_closedBall (0:E3) r) fun x hx =>
    hv x ((not_le.mp (mt mem_closedBall_zero_iff.mpr hx)).trans_le (toLp_ge x))) _

lemma sum_mass {v w : Sm} {r s : ℝ}
    (hv : ∀ x, r < euclideanLength x → (v:E3 → ℝ) x = 0)
    (hw : ∀ x, s < euclideanLength x → (w:E3 → ℝ) x = 0)
    (a : MultiIndex) :
    (∫ x, |(pa a (v+w):E3 → ℝ) x|) ≤
      (∫ x, |(pa a v:E3 → ℝ) x|) + (∫ x, |(pa a w:E3 → ℝ) x|) := by
  have h₁ := compact_derivative hv a
  have h₂ := compact_derivative hw a
  rw [map_add,← integral_add h₁ h₂]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (h₁.add h₂)
    (ae_of_all _ fun _ => abs_add_le ..)

def indices := (mi 6).filter (· ≠ 0)
def total (w : MultiIndex → ℝ) :=
  (∑ a ∈ indices, ∑ b ∈ indices, room*w (a+b)) + (∑ a ∈ indices, w (a+a)) + room*w 0 + w 0

lemma parts {w : MultiIndex → ℝ} (hp : ∀ a, 0 ≤ w a) :
    (∑ a ∈ indices, ∑ b ∈ indices, room*w (a+b)) ≤ total w ∧
    (∑ a ∈ indices, w (a+a)) ≤ total w ∧ room*w 0 ≤ total w ∧ w 0 ≤ total w := by
  have h₁ : 0 ≤ ∑ a ∈ indices, ∑ b ∈ indices, room*w (a+b) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg room_nn (hp _)
  have h₂ : 0 ≤ ∑ a ∈ indices, w (a+a) := sum_nonneg fun _ _ => hp _
  have h₃ := mul_nonneg room_nn (hp 0)
  unfold total
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,hp 0]

variable {L : ℕ} {ε K H : ℝ} {F : 𝓢(ℝ,ℝ)} {D : DCutoff}

lemma scaled_correction (hL : 1 ≤ (L:ℝ)) (he : ε ∈ Set.Ioc (0:ℝ) (1/5))
    {v : Sm} (hv : ∀ x, 1 < euclideanLength x → (v:E3 → ℝ) x = 0)
    {B : ℝ} (hb : ∀ x, |(v:E3 → ℝ) x| ≤ B) (x : E3) (hx : x ≠ 0) :
    |(L:ℝ)^((3-ε)/2) * (v:E3 → ℝ) ((L:ℝ) • x)| ≤ B * euclideanLength x ^ (-(3-ε)/2) := by
  have hp := zero_lt_one.trans_le hL
  have h : 0 < euclideanLength x := norm_pos_iff.mpr (map_ne_zero_iff _ euclid.injective |>.mpr hx)
  have hB := (abs_nonneg _).trans (hb 0)
  by_cases hu : 1 < euclideanLength ((L:ℝ) • x)
  · rw [hv _ hu,mul_zero,abs_zero]; positivity
  have ht : (L:ℝ) ≤ (euclideanLength x)⁻¹ := by
    rw [← one_div,le_div_iff₀ h]
    change ¬ 1 < ‖euclid ((L:ℝ) • x)‖ at hu
    rw [map_smul,norm_smul_of_nonneg hp.le] at hu
    exact le_of_not_gt hu
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (L:ℝ)^((3-ε)/2)),mul_comm]
  rw [neg_div,Real.rpow_neg h.le,← Real.inv_rpow h.le]
  exact mul_le_mul (hb _) (Real.rpow_le_rpow hp.le ht (by linarith [he.2])) (by positivity) hB

theorem join (hL : 1 < L) (he : ε ∈ Set.Ioc (0:ℝ) (1/5))
    (hK : 0 < K) (hH : 0 < H)
    (X : CovarianceData K 6 L ε) (Y : CovarianceData H 6 L ε) (hy : Y.Cp = Y.C)
    {w : MultiIndex → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hoff : ∀ x, 1 < euclideanLength x → (X.C-Y.C : Sm).val x = 0)
    (hb : ∀ a : MultiIndex, (∀ x, |(pa a (X.C-Y.C):E3 → ℝ) x| ≤ w a) ∧
      (∫ x, |(pa a (X.C-Y.C):E3 → ℝ) x|) ≤ room*w a)
    {Γ : R3 → ℝ} {P : Measure Sm} (hp : Gaussian Γ P)
    (hΓ : ∀ x, (Y.Γ + (X.C-Y.C) : Sm).val x = Γ (euclid x)) :
    ∃ Z : CovarianceData (K+H+total w) 6 L ε, Z.C = X.C ∧ Z.Cp = Y.C ∧
      (∀ x, (Z.Γ:E3 → ℝ) x = Γ (euclid x)) ∧ ∃ M : FluctuationLaw Z, M.P = P := by
  let v := X.C-Y.C
  let G := Y.Γ+v
  have hL' : 1 < (L:ℝ) := by exact_mod_cast hL
  have h₀ (x) (hx : (L:ℝ) < euclideanLength x) := Y.support _ hx.le
  obtain ⟨h₁,h₂,h₃,h₄⟩ := parts hw
  have hnn : 0 ≤ total w := (hw 0).trans h₄
  have hv (x) : |(v:E3 → ℝ) x| ≤ w 0 := by simpa only [pa_zero] using (hb 0).1 x
  have H' : H ≤ K+H+total w := by linarith
  have hx : K ≤ K+H+total w := by linarith
  let Z : CovarianceData (K+H+total w) 6 L ε := by
    refine ⟨G,X.C,Y.C,gaussian_positive hp hΓ,?_,?_,?_,?_,?_,?_,?_,
      X.reflection_C,Y.reflection_C,?_,?_⟩
    · intro i x
      change (Y.Γ:E3 → ℝ) _ + ((X.C:E3 → ℝ) _ - (Y.C:E3 → ℝ) _) = _
      rw [Y.reflection,X.reflection_C,Y.reflection_C]; rfl
    · intro x h
      change (Y.Γ:E3 → ℝ) x + (v:E3 → ℝ) x = 0
      rw [Y.support x h,hoff x (hL'.trans_le h),zero_add]
    · refine le_trans (sum_le_sum fun a _ => sum_le_sum fun b _ =>
        (sum_mass h₀ hoff (a+b)).trans (add_le_add le_rfl (hb (a+b)).2)) ?_
      simp only [sum_add_distrib]
      exact (add_le_add Y.derivativeL1 h₁).trans (by linarith)
    · refine le_trans (b := ∑ a ∈ indices, (|(pa (a+a) Y.Γ:E3 → ℝ) 0| + w (a+a)))
        (sum_le_sum fun a _ => ?_) ?_
      · rw [show G = Y.Γ + v from rfl,map_add]
        exact (abs_add_le _ _).trans (add_le_add le_rfl ((hb (a+a)).1 0))
      rw [sum_add_distrib]
      exact (add_le_add Y.derivativeOrigin h₂).trans (by linarith)
    · have hm := (sum_mass h₀ hoff 0).trans (add_le_add le_rfl (hb 0).2)
      simp only [pa_zero] at hm
      have hl := Real.one_le_rpow hL'.le (by linarith [he.1] : 0 ≤ (3+ε)/2)
      refine hm.trans ((add_le_add Y.gammaL1
        (h₃.trans (le_mul_of_one_le_right hnn hl))).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · exact (add_le_add Y.gammaOrigin (((le_abs_self _).trans (hv 0)).trans h₄)).trans
        (by linarith)
    · intro x
      have h := Y.covariance_split x
      rw [hy] at h
      change _ = (Y.Γ:E3 → ℝ) x + ((X.C:E3 → ℝ) x - (Y.C:E3 → ℝ) x) + _
      linarith only [h]
    · intro a ha x hx'
      exact ⟨(X.shortDistance a ha x hx').1.trans hx,(Y.shortDistance a ha x hx').1.trans H'⟩
    · intro x hne hlt
      change |(L:ℝ)^((3-ε)/2) * ((Y.Γ:E3 → ℝ) _ + (v:E3 → ℝ) _)| ≤ _
      rw [mul_add]
      refine (abs_add_le _ _).trans ((add_le_add (Y.scaledGamma x hne hlt)
        (scaled_correction hL'.le he hoff hv x hne)).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
  exact ⟨Z,rfl,rfl,hΓ,⟨P,hp.1,hp.2.1,hp.2.2.1,fun x y =>
    (hp.2.2.2 x y).trans (hΓ _).symm⟩,rfl⟩

end
end ConformalQFT.Lattice.Bridge
