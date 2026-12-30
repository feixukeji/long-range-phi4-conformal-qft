import ConformalQFT.WightmanChain

/-! Estimates for clipped products. The probability-space expression
retains the scalar multiplying each vector, so the bound can compare
two different clipping levels. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1450000
variable {ν : Law} [IsProbabilityMeasure ν] {Δ : ℝ} {S : Moments}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {n m : ℕ} {r M N : ℝ}

def weighted (a : ℂ) (u : Word) (φ : Config) := a * val u.val φ

lemma weighted_mem (ν : Law) [IsProbabilityMeasure ν] (a : ℂ) (u : Word) :
    MemLp (weighted a u) 2 ν := (val_mem ν u.val).const_mul a

omit [CompleteSpace H] [IsProbabilityMeasure ν] in
lemma weighted_inner (hv : RealizesWords ν V) (a b : ℂ) (u v : Word) :
    ⟪a • V u,b • V v⟫_ℂ = form ν timePlane.reflect (weighted a u) (weighted b v) := by
  rw [inner_smul_left,inner_smul_right,hv.2,gramWord,form,form,← integral_const_mul,
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun φ => by simp only [weighted,map_mul]; ring)

omit [CompleteSpace H] in
lemma weighted_norm (hi : IsScaleInvariantField Δ ν) (hv : RealizesWords ν V)
    (a b : ℂ) (u v : Word) :
    ‖a • V u-b • V v‖^2 ≤ ∫ φ, ‖weighted a u φ-weighted b v φ‖^2 ∂ν := by
  let f := weighted a u - weighted b v
  let θ := timePlane.reflect
  have hm := timePlane.preserves hi
  have hint (a b : ℂ) (i j : Word) :
      Integrable (fun φ => conj (weighted a i (θ φ)) * weighted b j φ) ν :=
    ((weighted_mem ν a i).comp_measurePreserving hm).star.integrable_mul (weighted_mem ν b j)
  have he : ⟪a • V u-b • V v,a • V u-b • V v⟫_ℂ = ∫ φ, conj (f (θ φ)) * f φ ∂ν := by
    rw [inner_sub_left,inner_sub_right,inner_sub_right]
    simp only [weighted_inner hv,form]
    rw [← integral_sub (hint a a u u) (hint a b u v),← integral_sub (hint b a v u) (hint b b v v),
      ← integral_sub ((hint a a u u).sub' (hint a b u v)) ((hint b a v u).sub' (hint b b v v))]
    exact integral_congr_ae (ae_of_all _ fun φ => by simp only [f,Pi.sub_apply,map_sub]; ring)
  have hf : MemLp f 2 ν := (weighted_mem ν a u).sub (weighted_mem ν b v)
  have h₁ := (memLp_two_iff_integrable_sq_norm hf.1).mp hf
  have h₂ : Integrable (fun φ => ‖f (θ φ)‖^2) ν := hm.integrable_comp_of_integrable h₁
  have h : ‖∫ φ, conj (f (θ φ)) * f φ ∂ν‖ ≤
      ∫ φ, (‖f (θ φ)‖^2 + ‖f φ‖^2)/2 ∂ν := by
    refine norm_integral_le_of_norm_le ((h₂.add h₁).div_const _) (ae_of_all _ fun φ => ?_)
    rw [norm_mul,Complex.norm_conj]
    nlinarith [sq_nonneg (‖f (θ φ)‖-‖f φ‖)]
  have he' : (∫ φ, ‖f (θ φ)‖^2 ∂ν) = ∫ φ, ‖f φ‖^2 ∂ν :=
    (integral_map hm.measurable.aemeasurable (by rw [hm.map_eq]; exact h₁.1)).symm.trans
      (by rw [hm.map_eq])
  rw [← he,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm,integral_div,
    integral_add h₂ h₁,he',add_self_div_two] at h
  exact h

def valueAt (x : Sites n) (f : Tests n) (φ : Config) (i : Fin n) :=
  φ (placeTest (x i) (f i))

def chopped (M : ℝ) (t : ℝ) := M * clip (M⁻¹ * t)

lemma chopped_id (hp : 0 < M) {t : ℝ} (ht : |t| ≤ M) : chopped M t = t := by
  have h : |M⁻¹ * t| ≤ 1 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    exact ht
  rw [chopped,clip_eq h,mul_inv_cancel_left₀ hp.ne']

lemma chopped_bound (hp : 0 < M) (t : ℝ) : |chopped M t| ≤ M := by
  rw [chopped,abs_mul,abs_of_pos hp]
  exact mul_le_of_le_one_right hp.le (clip_bound _)

lemma chopped_le (hp : 0 < M) (t : ℝ) : |chopped M t| ≤ |t| := by
  rcases le_total |t| M with h|h
  · rw [chopped_id hp h]
  exact (chopped_bound hp t).trans h

def crop (M : ℝ) (x : Sites n) (f : Tests n) (φ : Config) : ℂ :=
  ∏ i, (chopped M (valueAt x f φ i) : ℂ)

lemma val_ofFn (f : Tests n) (φ : Config) :
    val (List.ofFn f) φ = ∏ i, (clip (φ (f i)) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ,val_cons,ih,Fin.prod_univ_succ]

lemma crop_eq (M : ℝ) (x : Sites n) (f : Tests n) (φ : Config) :
    crop M x f φ = (M:ℂ)^n * val (placed x (scaledTests M f)) φ := by
  simp only [crop,chopped,valueAt,placed,val_ofFn,scaledTests,placeTest,map_smul,smul_eq_mul,
    Complex.ofReal_mul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

lemma crop_mem (ν : Law) [IsProbabilityMeasure ν] (M : ℝ) (x : Sites n) (f : Tests n) :
    MemLp (crop M x f) 2 ν := by
  simp_rw [show crop M x f = fun φ => (M:ℂ)^n * val (placed x (scaledTests M f)) φ from
    funext (crop_eq M x f)]
  exact (val_mem ..).const_mul _

lemma crop_norm (hp : 0 < M) (x : Sites n) (f : Tests n) (φ : Config) :
    ‖crop M x f φ‖ ≤ M^n := by
  rw [crop_eq,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le]
  exact mul_le_of_le_one_right (by positivity) (val_bound ..)

lemma truncated_norm_real (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (hr : 0 < r) {f : Tests n} (hf : Localized r f)
    {x : Sites n} (hx : positiveTimes x) (M N : ℝ) :
    ‖truncated V r M f (wick ∘ x) - truncated V r N f (wick ∘ x)‖^2 ≤
      ∫ φ, ‖crop M (locations r x) f φ - crop N (locations r x) f φ‖^2 ∂ν := by
  simp only [truncated,chain_real hi hc hv hr (localized_scaled hf _) hx,
    vec_eq (support_locations hr (localized_scaled hf _) hx),crop_eq]
  exact weighted_norm hi hv _ _ _ _

lemma truncated_inner_real (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (hr : 0 < r) {f : Tests n} (hf : Localized r f)
    {x : Sites n} (hx : positiveTimes x) {s : ℝ} (hs : 0 < s)
    {g : Tests m} (hg : Localized s g) {y : Sites m} (hy : positiveTimes y) (M N : ℝ) :
    ⟪truncated V r M f (wick ∘ x),truncated V s N g (wick ∘ y)⟫_ℂ =
      form ν timePlane.reflect (crop M (locations r x) f) (crop N (locations s y) g) := by
  simp only [truncated,chain_real hi hc hv hr (localized_scaled hf _) hx,
    chain_real hi hc hv hs (localized_scaled hg _) hy,
    vec_eq (support_locations hr (localized_scaled hf _) hx),
    vec_eq (support_locations hs (localized_scaled hg _) hy),weighted_inner hv]
  simp only [form,weighted,crop_eq]

end
end ConformalQFT.Spacetime.Wick
