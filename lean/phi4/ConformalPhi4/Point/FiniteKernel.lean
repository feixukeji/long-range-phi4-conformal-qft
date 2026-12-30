import ConformalPhi4.Point.ProductLimit
import ConformalPhi4.Point.Removal

/-! 固定尺度任意偶数阶的真实密度。平移不变性使每个 q 的
点积可由同一个原点的偶矩控制，故可用支配收敛去体积。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Limit Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B : ℝ} {A : D.Dynamics P ε}
  {n k m : ℕ} {F : Dynamics.Frame A g μ C B} {U : PairPlan P} {ν : Law}

private lemma prod_even (hn : 0 < n) (he : Even n) (f : Fin n → ℝ) :
    |∏ i, f i| ≤ ∑ i, (f i)^n := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨j,_,hj⟩ := univ.exists_max_image (fun i => |f i|) univ_nonempty
  rw [abs_prod]
  refine le_trans ?_ (single_le_sum (f := fun i => (f i)^n) (fun _ _ => he.pow_nonneg _)
    (mem_univ j))
  simpa only [prod_const,card_univ,Fintype.card_fin,he.pow_abs] using
    prod_le_prod (s := univ) (f := fun i => |f i|) (g := fun _ => |f j|)
      (fun _ _ => abs_nonneg _) hj

variable (d : WardCase F U ν)

include d in
theorem raw_bound (k m : ℕ) (hn : 0 < n) (he : Even n) :
    ∃ H ≥ (0:ℝ), ∀ q (y : Fin n → E3),
      |sample (d.data.gaussian k m) (weightAt D (scalingDimension ε) g μ P.L k m 0)
        (Limit.productAt y) q| ≤ H := by
  let z := fun _ : Fin n => (0:E3)
  let W := weightAt D (scalingDimension ε) g μ P.L k m 0
  let γ := d.data.gaussian k m
  obtain ⟨H,hH⟩ := (product_volume d k m z).bddAbove_range
  refine ⟨∑ _i : Fin n, |H|,sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  intro q y
  have law := d.data.law k m q
  have := law.1
  let Z := ∫ φ, W q φ ∂γ q
  have hn₀ (φ) : 0 < W q φ := Real.exp_pos _
  have hz : 0 < Z := integral_exp_pos
    (weight_int (f := 0) P.odd.pos d.positive law HasCompactSupport.zero μ)
  have hi (i : Fin n) : Integrable (fun φ => W q φ * ((φ:E3 → ℝ) (y i))^n) (γ q) := by
    simpa only [W,γ,powers,pow_zero,mul_one] using
      powers_int P.odd.pos (dim_lower A) d.positive law HasCompactSupport.zero μ n 0 (y i) 0
  have hu (i : Fin n) : (∫ φ, W q φ * ((φ:E3 → ℝ) (y i))^n ∂γ q) ≤ |H| * Z := by
    have h : (∫ φ, W q φ * Limit.productAt z φ ∂γ q) / Z ≤ |H| :=
      (hH (Set.mem_range_self q)).trans (le_abs_self _)
    have ha : (∫ φ, W q φ * ((φ:E3 → ℝ) (y i))^n ∂γ q) =
        ∫ φ, W q φ * Limit.productAt z φ ∂γ q := by
      simp only [W,weightAt_zero,Limit.productAt,z,prod_const,card_univ,Fintype.card_fin]
      exact stationary_product P.odd.pos law g μ (u := fun x => x^n) (by fun_prop) (y i)
    rw [ha]; exact (div_le_iff₀ hz).mp h
  obtain ⟨_,_,hG⟩ := gaussian_GF P.odd.pos (dim_lower A) law
  have hi' := product_int (weight_um (f := 0) P.odd.pos d.positive law hG HasCompactSupport.zero μ) hG.um y
  change |(∫ φ, W q φ * Limit.productAt y φ ∂γ q) / Z| ≤ _
  rw [abs_div,abs_of_pos hz,div_le_iff₀ hz,sum_mul]
  refine (abs_integral_le_integral_abs).trans ((integral_mono hi'.abs
    (integrable_finsetSum univ fun i _ => hi i) ?_).trans ?_)
  swap
  · erw [integral_finsetSum _ (fun i _ => hi i)]
    exact sum_le_sum fun i _ => hu i
  intro φ
  change |W q φ * Limit.productAt y φ| ≤ ∑ i, W q φ * ((φ:E3 → ℝ) (y i))^n
  rw [abs_mul,abs_of_pos (hn₀ φ),← mul_sum]
  exact mul_le_mul_of_nonneg_left (prod_even hn he (fun i => (φ:E3 → ℝ) (y i))) (hn₀ φ).le

def normalization (P : Plan N) (ε : ℝ) (k n : ℕ) := (((P.L:ℝ)^k)^(scalingDimension ε))^n

def finiteKernel (w : LimitData A g μ ν) (k : ℕ) (x : Fin n → R3) :=
  normalization P ε k n * rawMoment w k k (fun i => barePoint ((P.L:ℝ)^k) (x i))

lemma torus_raw (w : LimitData A g μ ν) (k q : ℕ) (x : Fin n → R3) :
    torusAt w n k q x = normalization P ε k n *
      sample (w.gaussian k k) (weightAt D (scalingDimension ε) g μ P.L k k 0)
        (Limit.productAt (fun i => barePoint ((P.L:ℝ)^k) (x i))) q := by
  let Λ := (P.L:ℝ)^k
  have h (φ) : fields (scalingDimension ε) Λ x φ =
      normalization P ε k n * Limit.productAt (fun i => barePoint Λ (x i)) φ := by
    rw [fields,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]; rfl
  change avg _ _ (fields _ Λ _) = _
  unfold sample avg
  simp_rw [h,mul_left_comm _ (normalization P ε k n),integral_const_mul,mul_div_assoc]
  rfl

include d in
theorem finite_volume (k : ℕ) (x : Fin n → R3) :
    Tendsto (fun q => torusAt d.data n k q x) atTop (𝓝 (finiteKernel d.data k x)) := by
  simp_rw [torus_raw]
  exact (product_volume d k k _).const_mul _

include d in
theorem finite_moment (k : ℕ) (hn : 0 < n) (he : Even n)
    (f : Fin n → Test) (hf : ∀ i, HasCompactSupport (f i)) :
    (∫ φ, ∏ i, φ (f i) ∂d.data.vol k k) =
      ∫ x, (∏ i, f i (x i)) * finiteKernel d.data k x := by
  obtain ⟨H,_,hH⟩ := raw_bound d k k hn he
  let S := fun x : Fin n → R3 => ∏ i, f i (x i)
  have hi : Integrable S := Integrable.fintype_prod (μ := fun _ => volume)
    (f := fun i => ⇑(f i)) fun i => (f i).integrable
  refine tendsto_nhds_unique (torus_test_limit d k f hf)
    (tendsto_integral_filter_of_dominated_convergence
      (F := fun q x => S x * torusAt d.data n k q x)
      (fun x => |S x| * (|normalization P ε k n| * H)) ?_ ?_
      (hi.abs.mul_const _) (ae_of_all _ fun x => tendsto_const_nhds.mul (finite_volume d k x)))
  · refine Eventually.of_forall fun q => ?_
    have := (d.data.law k k q).1
    exact ((Finset.measurable_prod _ fun i _ => (f i).continuous.measurable.comp
      (measurable_pi_apply i)).mul (torus_meas n D _ _ _ P.L k k q)).aestronglyMeasurable
  exact Eventually.of_forall fun q => ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_mul,torus_raw,abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hH q _) (abs_nonneg _)) (abs_nonneg _)

end
end ConformalPhi4.Point
