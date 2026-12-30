import ConformalPhi4.Limit.PointLimit

/-! 固定 n,m 时任意位置两点的六次矩。用平移不变的无源八次矩和
四倍源指数矩，常数不随 q、x、y 改变。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical
open BMS.FluctuationLaw (smearSource)
variable {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N} {D : DCutoff}
  {ε g μ Δ : ℝ} {A : D.Dynamics P ε} {f : Test} {L n m q j k : ℕ}
  {γ : ℕ → Measure Sm} {x y : E3}

lemma sixth_eighth {a : ℝ} (ha : 0 ≤ a) (hj : j+k ≤ 6) (x y : ℝ) :
    a * |x^j * y^k| ≤ 1 + x^8 + y^8 + a^4 := by
  let M := max 1 (max |x| |y|)
  have hm : 1 ≤ M := le_max_left ..
  have hn : 0 ≤ M := zero_le_one.trans hm
  have h : |x^j * y^k| ≤ M^6 := by
    rw [abs_mul,abs_pow,abs_pow]
    refine le_trans ?_ (pow_le_pow_right₀ hm hj)
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ((le_max_left ..).trans (le_max_right ..)) _)
      (pow_le_pow_left₀ (abs_nonneg _) ((le_max_right ..).trans (le_max_right ..)) _) (by positivity)
      (by positivity)
  have h₁ : M^8 ≤ 1+x^8+y^8 := by
    rcases le_total |x| |y| with h|h
    · unfold M; rw [max_eq_right h]; rcases le_total 1 |y| with hy|hy
      · rw [max_eq_right hy,Even.pow_abs (by decide : Even 8)]
        exact le_add_of_nonneg_left (by positivity)
      rw [max_eq_left hy,one_pow]; linarith [show 0 ≤ x^8 by positivity,show 0 ≤ y^8 by positivity]
    unfold M; rw [max_eq_left h]; rcases le_total 1 |x| with hx|hx
    · rw [max_eq_right hx,Even.pow_abs (by decide : Even 8)]
      linarith [show 0 ≤ y^8 by positivity]
    rw [max_eq_left hx,one_pow]; linarith [show 0 ≤ x^8 by positivity,show 0 ≤ y^8 by positivity]
  rcases le_total a (M^2) with h₂|h₂
  · exact (mul_le_mul h₂ h (abs_nonneg _) (sq_nonneg _)).trans
      ((show M^2 * M^6 = M^8 by ring).le.trans (h₁.trans (le_add_of_nonneg_right (by positivity))))
  have h₃ : M^6 ≤ a^3 := by rw [show 6 = 2*3 by decide,pow_mul]; gcongr
  exact (mul_le_mul_of_nonneg_left (h.trans h₃) ha).trans
    ((show a*a^3 = a^4 by ring).le.trans (le_add_of_nonneg_left (by positivity)))

lemma weightAt_zero (D : DCutoff) (Δ g μ : ℝ) (L n m q : ℕ) (φ : Sm) :
    weightAt D Δ g μ L n m 0 q φ = Real.exp (-D.V Δ g μ (side L (n+m) q) φ) := by
  simp [weightAt,gibbs,smearSource,bareSource,nextSource]

lemma weight_four (D : DCutoff) (Δ g μ : ℝ) (L n m q : ℕ) (f : Test) (φ : Sm) :
    weightAt D Δ g μ L n m ((4:ℝ) • f) q φ =
      weightAt D Δ g μ L n m 0 q φ * Real.exp (smearSource (bareSource ((L:ℝ)^n) Δ f) φ)^4 := by
  rw [weightAt_zero,weightAt,gibbs,Real.exp_add]
  congr 1
  rw [← Real.exp_nat_mul,smearSource,smearSource,← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [bareSource,nextSource]; ring

def PowerBound (γ : ℕ → Measure Sm) (W : ℕ → Sm → ℝ) :=
  ∃ B : ℝ, ∀ q j k : ℕ, j+k ≤ 6 → ∀ x y : E3, |sample γ W (powers j k x y) q| ≤ B

lemma eighth_stationary (hL : 1 ≤ L) (law : D.Gaussian Δ L (n+m) q (γ q))
    (g μ : ℝ) (x : E3) :
    (∫ φ, weightAt D Δ g μ L n m 0 q φ * powers 8 0 x 0 φ ∂γ q) =
    (∫ φ, weightAt D Δ g μ L n m 0 q φ * powers 8 0 0 0 φ ∂γ q) := by
  simp only [powers,pow_zero,mul_one,weightAt_zero]
  exact stationary_product hL law g μ (u := fun t => t^8) (by fun_prop) x

lemma weight_int (hL : 1 ≤ L) (hg : 0 < g) (law : D.Gaussian Δ L (n+m) q (γ q))
    (hf : HasCompactSupport f) (μ : ℝ) : Integrable (weightAt D Δ g μ L n m f q) (γ q) :=
  gibbs_integrable hL hg law _ _ (bareSource_BC
    (pow_pos (by exact_mod_cast hL : 0 < (L:ℝ)) _) Δ hf)

set_option maxHeartbeats 800000 in
theorem powers_bound (hs : SingleFormula D P ε) (hc : A.Critical g μ) (hg : 0 < g)
    (law : ∀ q, D.Gaussian (BMS.scalingDimension ε) P.L (n+m) q (γ q))
    (h0 : PowerLimits γ (weightAt D (BMS.scalingDimension ε) g μ P.L n m 0))
    (hf : HasCompactSupport f) :
    PowerBound γ (weightAt D (BMS.scalingDimension ε) g μ P.L n m f) := by
  let Δ := BMS.scalingDimension ε
  let W := weightAt D Δ g μ P.L n m
  let Z := fun (u : Test) q => ∫ φ, W u q φ ∂γ q
  have hf' : HasCompactSupport ((4:ℝ) • f : Test) :=
    HasCompactSupport.smul_left (f := fun _ => (4:ℝ)) hf
  choose cut hu using fun q => D.exists_cut Δ P.odd.pos hg μ n m q
  obtain ⟨B,hB⟩ := (h0 8 0 (by decide) 0 0).bddAbove_range
  obtain ⟨C,hC⟩ := ((cut_moments hs hc hg hu).2 _ hf').bddAbove_range
  have hZ (q) : 0 < Z 0 q := by
    have := (law q).1
    exact integral_exp_pos (weight_int (f := 0) P.odd.pos hg (law q) HasCompactSupport.zero μ)
  have h4 (q) : Z ((4:ℝ) • f) q ≤ C * Z 0 q := by
    have h : Abstract.lap (cut q) ((4:ℝ) • f) ≤ C := hC (Set.mem_range_self q)
    rw [Abstract.lap,(cut_laplace P.odd.pos hg (hu q) (law q) hf').2] at h
    apply (div_le_iff₀ (hZ q)).mp
    simpa only [Z,W,weightAt_zero] using! h
  have h8 (q) (x : E3) : (∫ φ, W 0 q φ * powers 8 0 x 0 φ ∂γ q) ≤ B * Z 0 q := by
    rw [show (∫ φ, W 0 q φ * powers 8 0 x 0 φ ∂γ q) = _ from
      eighth_stationary P.odd.pos (law q) g μ x]
    exact (div_le_iff₀ (hZ q)).mp (hB (Set.mem_range_self q))
  refine ⟨1+|B|+|B|+|C|,fun q j k hj x y => ?_⟩
  have hZ' : Z 0 q ≤ Z f q := by
    simp only [Z,W,weightAt_zero]
    exact gibbs_jensen P.odd.pos hg (law q) μ _ (bareSource_BC
      (pow_pos (zero_lt_one.trans P.L1) _) Δ hf)
  have hi : Integrable (W 0 q) (γ q) := weight_int (f := 0) P.odd.pos hg (law q) HasCompactSupport.zero μ
  have hi' : Integrable (W ((4:ℝ) • f) q) (γ q) := weight_int P.odd.pos hg (law q) hf' μ
  have hj' (x) : Integrable (fun φ => W 0 q φ * powers 8 0 x 0 φ) (γ q) :=
    powers_int (f := 0) P.odd.pos (dim_lower A) hg (law q) HasCompactSupport.zero μ 8 0 x 0
  change |(∫ φ, W f q φ * powers j k x y φ ∂γ q) / Z f q| ≤ _
  rw [abs_div,abs_of_pos ((hZ q).trans_le hZ'),div_le_iff₀ ((hZ q).trans_le hZ'),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (((hi.add (hj' x)).add (hj' y)).add hi')
    (ae_of_all _ fun φ => ?_)).trans ?_
  · simp only [Pi.add_apply,W,weight_four,powers,pow_zero,mul_one]
    let t := Real.exp (smearSource (bareSource ((P.L:ℝ)^n) Δ f) φ)
    have hw : weightAt D Δ g μ P.L n m f q φ = W 0 q φ * t := by
      rw [show W 0 q φ = _ from weightAt_zero ..,weightAt,gibbs,Real.exp_add]
    have hp : 0 < W 0 q φ := Real.exp_pos _
    rw [hw,Real.norm_eq_abs,abs_mul,abs_of_pos (mul_pos hp (Real.exp_pos _))]
    exact (mul_assoc ..).le.trans ((mul_le_mul_of_nonneg_left
      (sixth_eighth (show 0 ≤ t from (Real.exp_pos _).le) hj ((φ:E3 → ℝ) x) ((φ:E3 → ℝ) y))
        hp.le).trans_eq (by unfold W t; ring))
  rw [integral_add' ((hi.add (hj' x)).add (hj' y)) hi',integral_add' (hi.add (hj' x)) (hj' y),
    integral_add' hi (hj' x)]
  change Z 0 q + _ + _ + Z ((4:ℝ) • f) q ≤ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hZ' (by positivity : 0 ≤ 1+|B|+|B|+|C|))
  linarith only [h8 q x,h8 q y,h4 q,mul_le_mul_of_nonneg_right (le_abs_self B) (hZ q).le,
    mul_le_mul_of_nonneg_right (le_abs_self C) (hZ q).le]

end
end ConformalPhi4.Limit
