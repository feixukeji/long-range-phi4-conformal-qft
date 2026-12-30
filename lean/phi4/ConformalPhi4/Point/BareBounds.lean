import ConformalPhi4.Point.OneMove
import ConformalPhi4.Point.FiniteKernel

/-! 把估计归约到去体积后的裸坐标。只要在一个点平移到原点后
估计该点的移动量，其余点的格相位无需固定。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Limit Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B : ℝ} {A : D.Dynamics P ε}
  {n k : ℕ} {F : Dynamics.Frame A g μ C B} {U : PairPlan P} {ν : Law}

def bareKernel (d : LimitData A g μ ν) (k : ℕ) (x : Fin n → R3) :=
  rawMoment d k k (fun i => (x i).ofLp)

theorem bare_shift (w : LimitData A g μ ν) (k : ℕ) (x : Fin n → R3) (z : R3) :
    bareKernel w k (fun i => x i + z) = bareKernel w k x := by
  apply congrArg (limUnder atTop)
  funext q
  have law := w.law k k q
  let W := weightAt D (scalingDimension ε) g μ P.L k k 0 q
  have hm : Measurable (fun φ => W φ * Limit.productAt (fun i => (x i).ofLp) φ) :=
    (weightAt_meas D _ _ _ P.odd.pos k k (show HasCompactSupport (0:Test) from
      HasCompactSupport.zero) q).mul (Finset.measurable_prod _ fun i _ => ev_meas_at _)
  unfold sample avg
  refine congrArg (· / _) ?_
  conv_rhs => rw [← gaussian_translate law z.ofLp,integral_map (translate_meas _).aemeasurable
    hm.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [law.2.2.2.2] with φ hφ
  simp only [W,weightAt_zero,Limit.productAt,V_translate D _ _ _ (side_positive P.odd.pos _ _) hφ,
    translate_apply]
  rfl

def bareMap (Λ : ℝ) (z : R3) (x : Fin n → R3) := fun i => Λ • (x i - z)

lemma bare_norm (Λ : ℝ) (hΛ : 0 < Λ) (z x y : R3) :
    ‖Λ • (x-z) - Λ • (y-z)‖ = Λ * ‖x-y‖ := by
  rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg hΛ.le]

lemma bare_conf {Λ : ℝ} (hΛ : 0 < Λ) (z : R3) {x : Fin n → R3}
    (hx : x ∈ Conf (Fin n) R3) : bareMap Λ z x ∈ Conf (Fin n) R3 := by
  intro i j he
  have h : Λ • (x i-z) = Λ • (x j-z) := he
  exact hx (sub_left_inj.mp (smul_right_injective _ hΛ.ne' h))

lemma bare_dist (hn : 2 ≤ n) {Λ : ℝ} (hΛ : 0 < Λ) (z : R3) (x : Fin n → R3) (i : Fin n) :
    neighborDistance hn (bareMap Λ z x) i = Λ * neighborDistance hn x i := by
  obtain ⟨j,hj,he⟩ := near_chosen hn x i
  obtain ⟨l,hl,hl'⟩ := near_chosen hn (bareMap Λ z x) i
  apply le_antisymm
  · rw [he,← bare_norm Λ hΛ z]
    exact near_le hn _ hj
  rw [hl',bareMap,bareMap,bare_norm Λ hΛ]
  exact mul_le_mul_of_nonneg_left (near_le hn _ hl) hΛ.le

lemma normalize_bound (hn : 2 ≤ n) (P : Plan N) (ε C : ℝ) (k : ℕ) (z : R3)
    (x : Fin n → R3) (hx : x ∈ Conf (Fin n) R3) :
    normalization P ε k n * densityBound hn (scalingDimension ε) C (bareMap ((P.L:ℝ)^k) z x) =
      densityBound hn (scalingDimension ε) C x := by
  have hp := pow_pos (zero_lt_one.trans P.L1) k
  have he (i) : ((P.L:ℝ)^k * neighborDistance hn x i)^(-scalingDimension ε) =
      ((P.L:ℝ)^k)^(-scalingDimension ε) * neighborDistance hn x i ^ (-scalingDimension ε) :=
    Real.mul_rpow hp.le (near_pos hn hx i).le
  simp only [normalization,densityBound,bare_dist hn hp,he,prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin]
  rw [Real.rpow_neg hp.le,inv_pow,mul_left_comm,mul_inv_cancel_left₀
    (pow_ne_zero _ (Real.rpow_pos_of_pos hp _).ne')]

lemma normalize_value (w : LimitData A g μ ν) (k : ℕ) (z : R3) (x : Fin n → R3) :
    finiteKernel w k x = normalization P ε k n * bareKernel w k (bareMap ((P.L:ℝ)^k) z x) := by
  let Λ := (P.L:ℝ)^k
  rw [← bare_shift w k (bareMap Λ z x) (Λ • z)]
  have he : (fun i => bareMap Λ z x i + Λ • z) = fun i => Λ • x i := by
    funext i; rw [bareMap,smul_sub,sub_add_cancel]
  rw [he]
  rfl

def BareBounds (w : LimitData A g μ ν) : Prop :=
  ∀ n (hn : 2 ≤ n), Even n →
    ∃ C > (0:ℝ), ∃ α > (0:ℝ), ∀ k, ∀ x ∈ Conf (Fin n) R3, ∀ i, x i = 0 →
      |bareKernel w k x| ≤ densityBound hn (scalingDimension ε) C x ∧
      ∀ y : Fin n → R3, (∀ j, j ≠ i → y j = x j) →
        4 * ‖y i‖ < neighborDistance hn x i →
        |bareKernel w k x - bareKernel w k y| ≤ densityBound hn (scalingDimension ε) C x *
          (‖y i‖ / neighborDistance hn x i)^α

theorem finite_of_bare (d : WardCase F U ν) (h : BareBounds d.data) :
    FiniteDensities (scalingDimension ε) d.data.vol := by
  intro n hn he
  obtain ⟨C,hC,α,hα,hb⟩ := h n hn he
  let T := fun k (x : Fin n → R3) => finiteKernel d.data k x
  have hh (k) (x : Fin n → R3) (hx : x ∈ Conf (Fin n) R3) (i : Fin n) :=
    hb k _ (bare_conf (pow_pos (zero_lt_one.trans P.L1) k) (x i) hx) i
      (by simp [bareMap])
  have hp (k : ℕ) : 0 < normalization P ε k n :=
    pow_pos (Real.rpow_pos_of_pos (pow_pos (zero_lt_one.trans P.L1) _) _) _
  refine ⟨C,T,hC,equicontinuous_of_move (Δ := scalingDimension ε) hn (by linarith [dim_lower A]) hC.le hα ?_,
    ?_,fun k f hf => finite_moment d k (by omega) he f hf⟩
  · intro k x hx y i hy hd
    let Λ := (P.L:ℝ)^k
    have hΛ : 0 < Λ := pow_pos (zero_lt_one.trans P.L1) _
    let y' := bareMap Λ (x i) y
    have h₁ (j) (hj : j ≠ i) : y' j = bareMap Λ (x i) x j := by simp only [y',bareMap,hy j hj]
    have h₂ : ‖y' i‖ = Λ * ‖x i-y i‖ := by
      rw [show y' i = Λ • (y i-x i) from rfl,norm_smul,Real.norm_of_nonneg hΛ.le,norm_sub_rev]
    have h₃ : 4 * ‖y' i‖ < neighborDistance hn (bareMap Λ (x i) x) i := by
      rw [h₂,bare_dist hn hΛ,mul_left_comm]
      exact mul_lt_mul_of_pos_left hd hΛ
    have h₄ := (hh k x hx i).2 y' h₁ h₃
    rw [h₂,bare_dist hn hΛ,mul_div_mul_left _ _ hΛ.ne'] at h₄
    unfold T
    rw [normalize_value _ _ (x i) x,normalize_value _ _ (x i) y,← mul_sub,abs_mul,
      abs_of_pos (hp k)]
    refine (mul_le_mul_of_nonneg_left h₄ (hp k).le).trans_eq ?_
    rw [← mul_assoc,normalize_bound hn P ε C k (x i) x hx]
  intro k x hx
  let i : Fin n := ⟨0,by omega⟩
  unfold T
  rw [normalize_value _ _ (x i) x,abs_mul,abs_of_pos (hp k)]
  exact (mul_le_mul_of_nonneg_left (hh k x hx i).1 (hp k).le).trans_eq
    (normalize_bound hn P ε C k (x i) x hx)

end
end ConformalPhi4.Point
