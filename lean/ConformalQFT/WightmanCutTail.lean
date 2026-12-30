import ConformalQFT.WightmanClip

/-! Exponential smallness of a change in clipping level in the Euclidean
norm. The constant is independent of all translations of the tests. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1350000
variable {ν : Law} [IsProbabilityMeasure ν] {Δ : ℝ} {S : Moments}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {n : ℕ} {r L J : ℝ} {f : Tests n}

def level (L : ℝ) (k : ℕ) := L*((k:ℝ)+1)

lemma level_pos (hl : 0 < L) (k : ℕ) : 0 < level L k := by unfold level; positivity
lemma level_le (hl : 0 < L) (k : ℕ) : level L k ≤ level L (k+1) := by
  unfold level; push_cast; linarith

def capSize (n : ℕ) (L : ℝ) (k : ℕ) := 2 * level L (k+1)^n

def Exponential (ν : Law) (L J : ℝ) (f : Tests n) :=
  ∀ i, (∫ φ, Real.exp (|φ (f i)| / L) ∂ν) ≤ J

def excess (L : ℝ) (x : Sites n) (f : Tests n) (φ : Config) :=
  ∑ i, Real.exp (|valueAt x f φ i| / L)

lemma excess_bound (hi : IsScaleInvariantField Δ ν)
    (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) (hl : 0 < L)
    (hf : Exponential ν L J f) (x : Sites n) :
    Integrable (excess L x f) ν ∧ (∫ φ, excess L x f φ ∂ν) ≤ n*J := by
  have hint (g : Test) : Integrable (fun φ => Real.exp (|φ g|/L)) ν := by
    simpa only [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hl),div_eq_inv_mul] using
      Growth.exp_abs_integrable he (L⁻¹ • g)
  have h (i : Fin n) : MeasurePreserving (act (move (shift (x i)))) ν ν := pull_preserves hi _ _
  have hm (i : Fin n) : (∫ φ, Real.exp (|valueAt x f φ i|/L) ∂ν) ≤ J := by
    refine le_trans (le_of_eq ?_) (hf i)
    have ha : Measurable (fun φ : Config => Real.exp (|φ (f i)|/L)) :=
      (((FieldBorel.cont_ev _).measurable.abs).div_const _).exp
    exact (integral_map (h i).measurable.aemeasurable ha.aestronglyMeasurable).symm.trans
      (by rw [(h i).map_eq])
  have hg (i : Fin n) : Integrable (fun φ => Real.exp (|valueAt x f φ i|/L)) ν := hint _
  refine ⟨integrable_finsetSum _ (fun i _ => hg i),?_⟩
  unfold excess
  rw [integral_finsetSum _ (fun i _ => hg i)]
  exact (Finset.sum_le_sum (fun i _ => hm i)).trans_eq (by simp)

lemma cap_bound (hl : 0 < L) (x : Sites n) (f : Tests n) (k : ℕ) (φ : Config) :
    ‖crop (level L k) x f φ - crop (level L (k+1)) x f φ‖^2 ≤
      (capSize n L k)^2 * Real.exp (-(k:ℝ)) * excess L x f φ := by
  have hE : 0 ≤ excess L x f φ := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  by_cases h : ∀ i, |valueAt x f φ i| ≤ level L k
  · have he (l : ℕ) (hle : level L k ≤ level L l) : crop (level L l) x f φ =
        ∏ i, (valueAt x f φ i : ℂ) := by
      exact Finset.prod_congr rfl fun i _ =>
        congrArg Complex.ofReal (chopped_id (level_pos hl _) ((h i).trans hle))
    rw [he k le_rfl,he _ (level_le hl k),sub_self,norm_zero]
    norm_num
    positivity
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hexp : Real.exp k ≤ excess L x f φ := by
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun j => Real.exp (|valueAt x f φ j|/L)) (fun _ _ => (Real.exp_pos _).le)
      (Finset.mem_univ i))
    rw [Real.exp_le_exp,le_div_iff₀ hl]
    unfold level at hi
    linarith
  have h₁ : 1 ≤ Real.exp (-(k:ℝ)) * excess L x f φ := by
    rw [Real.exp_neg,one_le_inv_mul₀ (Real.exp_pos _)]
    exact hexp
  rw [mul_assoc]
  refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) h₁)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [capSize,two_mul]
  exact (norm_sub_le ..).trans (add_le_add
    ((crop_norm (level_pos hl k) ..).trans
      (pow_le_pow_left₀ (level_pos hl _).le (level_le hl _) _))
    (crop_norm (level_pos hl _) ..))

def size (n : ℕ) (L J : ℝ) (k : ℕ) := capSize n L k * (1+n*J)

lemma size_pos (hl : 0 < L) (hj : 0 < J) (n k : ℕ) : 0 < size n L J k := by
  unfold size capSize level
  positivity

lemma cut_real (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) (hv : RealizesWords ν V)
    (hl : 0 < L) (hj : 0 < J) (hf : Exponential ν L J f)
    (hr : 0 < r) (hs : Localized r f) (k : ℕ) {x : Sites n} (hx : positiveTimes x) :
    ‖truncated V r (level L k) f (wick ∘ x) - truncated V r (level L (k+1)) f (wick ∘ x)‖ ≤
      size n L J k * Real.exp (-((k:ℝ)/2)) := by
  have hp := size_pos hl hj n k
  apply le_of_sq_le_sq _ (by positivity)
  let y := locations r x
  obtain ⟨hI,hE⟩ := excess_bound hi he hl hf y
  have hm := (crop_mem ν (level L k) y f).sub (crop_mem ν (level L (k+1)) y f)
  refine (truncated_norm_real hi hc hv hr hs hx _ _).trans ?_
  refine (integral_mono ((memLp_two_iff_integrable_sq_norm hm.1).mp hm)
    (hI.const_mul _) (cap_bound hl y f k)).trans ?_
  rw [integral_const_mul,size,mul_pow,mul_pow (capSize ..),sq (Real.exp _),← Real.exp_add,
    show -((k:ℝ)/2) + -(k/2) = -(k:ℝ) by ring,mul_right_comm _ ((1+n*J)^2)]
  refine mul_le_mul_of_nonneg_left (hE.trans ?_) (by positivity)
  nlinarith [sq_nonneg (n*J),show 0 ≤ (n:ℝ)*J by positivity]

end
end ConformalQFT.Spacetime.Wick
