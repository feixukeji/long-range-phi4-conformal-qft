import ConformalPhi4.Limit.Gaussian
import ConformalPhi4.Limit.Vector

/-! (6.2) 在实际周期高斯律上。用 Wick 多项式的恒等式及空间分部积分
写出势变分，保留 c-P(0)。所有期望都按各自的配分函数归一化。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Ward1 (BC Gf Vf v0 v1 v2 NN XX DD VF)

variable {D : DCutoff} {Δ g μ a : ℝ} {L M q : ℕ} {γ : Measure Sm} {j : E3 → ℝ}

theorem Vf_cell (D : DCutoff) (Δ g μ a : ℝ) (φ : Sm) :
    Vf (cellWeight a) g μ (D.P Δ 0 1 0) φ = D.V Δ g μ a φ := by
  rw [Vf,← int_R3,DCutoff.V,← integral_indicator (cell_meas a)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases hx : x ∈ cell a
  · rw [Set.indicator_of_mem hx,cellWeight,if_pos (show euclid (WithLp.ofLp x) ∈ cell a from hx),
      one_mul]; rfl
  · rw [Set.indicator_of_notMem hx,cellWeight,
      if_neg (show euclid (WithLp.ofLp x) ∉ cell a from hx),zero_mul]

lemma Gf_cell (D : DCutoff) (Δ g μ a : ℝ) (j : E3 → ℝ) (φ : Sm) :
    Gf j (cellWeight a) g μ (D.P Δ 0 1 0) φ = gibbs D Δ g μ a j φ := by
  rw [Gf,Vf_cell,sub_eq_neg_add]; rfl

/-- 作用量的空间分部积分项。 -/
def transport (Δ g μ c : ℝ) (s : E3 → ℝ) (φ : Sm) :=
  ∫ x, s x * NN Δ g μ c ((φ : E3 → ℝ) x)

def diagonalV (g μ c : ℝ) (s : E3 → ℝ) (φ : Sm) :=
  ∫ x, s x * v2 g μ c ((φ : E3 → ℝ) x)

def pairV (g μ c : ℝ) (χ : E3 → ℝ) (K : E3 → E3 → ℝ) (φ : Sm) :=
  ∫ x, χ x * (v1 g μ c ((φ : E3 → ℝ) x) *
    ∫ y, χ y * (v1 g μ c ((φ : E3 → ℝ) y) * K x y))

def avg (γ : Measure Sm) (W F : Sm → ℝ) := (∫ φ, W φ * F φ ∂γ) / ∫ φ, W φ ∂γ

def cross (γ : Measure Sm) (W : Sm → ℝ) (g μ c : ℝ)
    (χ j : E3 → ℝ) (K : E3 → E3 → ℝ) :=
  ∫ x, j x * ∫ y, χ y * (K x y * avg γ W (fun φ => v1 g μ c ((φ : E3 → ℝ) y)))

def sourcePair (j : E3 → ℝ) (K : E3 → E3 → ℝ) := ∫ x, j x * ∫ y, j y * K x y

def variation (Δ : ℝ) (v : Fin 3 → E3 → ℝ) (s j : E3 → ℝ) (φ : Sm) :=
  ∫ x, j x * XX v (fun y => Δ * s y) φ x

def rhs (γ : Measure Sm) (W : Sm → ℝ) (Δ g μ c p : ℝ) (χ s j : E3 → ℝ)
    (K : E3 → E3 → ℝ) :=
  avg γ W (transport Δ g μ c s) + Δ * (c-p) * avg γ W (diagonalV g μ c s) +
  1/2 * sourcePair j K - cross γ W g μ c χ j K + 1/2 * avg γ W (pairV g μ c χ K)

lemma cross_quotient (γ : Measure Sm) (W : Sm → ℝ) (g μ c : ℝ)
    (χ j : E3 → ℝ) (K : E3 → E3 → ℝ) :
    cross γ W g μ c χ j K =
      (∫ x, j x * ∫ y, χ y * (K x y * ∫ φ, W φ * v1 g μ c ((φ : E3 → ℝ) y) ∂γ)) /
        ∫ φ, W φ ∂γ := by
  simp only [cross,avg,← mul_div_assoc,integral_div]

theorem finite_ward (hL : 1 ≤ L) (hg : 0 < g) (law : D.Gaussian Δ L M q γ)
    {C : Sm} (h : Ward1.GF γ id C) (hj : BC j) (μ : ℝ)
    {v : Fin 3 → E3 → ℝ} {s : E3 → ℝ} (hv : VF v s (cellWeight (side L M q))) :
    let W := gibbs D Δ g μ (side L M q) j
    let K := DD v (fun y => Δ * s y) C
    avg γ W (variation Δ v s j) =
      rhs γ W Δ g μ (D.P Δ 0 1 0) (D.P Δ ((L:ℝ)^M)⁻¹ 1 0) (cellWeight (side L M q)) s j K := by
  have := law.1
  have e := Ward1.ward_cut (Δ := Δ) (μ := μ) (c := D.P Δ 0 1 0) h hv hj
    (cellWeight_bc (side_positive hL M q)) (cellWeight_nonneg _) hg
  have eh : (C : E3 → ℝ) 0 = D.P Δ ((L:ℝ)^M)⁻¹ 1 0 := by
    have he := h.cov00 0 0
    simp only [id_eq,sub_self] at he
    simpa only [sq,← he] using Volume.diagonal hL law 0
  simp only [id_eq,Gf_cell,eh] at e
  intro W K
  have hp : 0 < ∫ φ, W φ ∂γ := integral_exp_pos (gibbs_integrable hL hg law μ _ hj)
  rw [rhs,cross_quotient]
  unfold avg variation
  dsimp only [W]
  rw [e,add_div,sub_div,add_div,add_div,mul_div_cancel_right₀ _ hp.ne']
  simp only [K,transport,diagonalV,pairV,sourcePair,mul_div_assoc]

/-- 同一环面上归一化后相减。α=1,b=0 是伸缩，α=0,b=Λ⁻¹ b₀ 是特殊共形。 -/
theorem subtracted_ward (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) (hg : 0 < g)
    (law : D.Gaussian Δ L M q γ) (hj : BC j) (μ α : ℝ) (b : R3) :
    let a := side L M q
    let ha := side_positive hL M q
    let v := truncated ha α b
    let s := sigma ha α b
    let W := gibbs D Δ g μ a
    let c := D.P Δ 0 1 0
    let p := D.P Δ ((L:ℝ)^M)⁻¹ 1 0
    ∃ C : Sm, (∀ x, (C : E3 → ℝ) x =
      ∑' z : DCutoff.Grid, D.P Δ ((L:ℝ)^M)⁻¹ 1 (euclid x + shift a z)) ∧
      let K := DD v (fun y => Δ * s y) C
      avg γ (W j) (variation Δ v s j) =
        (avg γ (W j) (transport Δ g μ c s) - avg γ (W 0) (transport Δ g μ c s)) +
        Δ * (c-p) * (avg γ (W j) (diagonalV g μ c s) - avg γ (W 0) (diagonalV g μ c s)) +
        1/2 * sourcePair j K - cross γ (W j) g μ c (cellWeight a) j K +
        1/2 * (avg γ (W j) (pairV g μ c (cellWeight a) K) -
                avg γ (W 0) (pairV g μ c (cellWeight a) K)) := by
  intro a ha v s W c p
  obtain ⟨C,hC,h⟩ := gaussian_GF hL hd law
  refine ⟨C,hC,?_⟩
  intro K
  have hv := truncated_vf ha α b
  have e := finite_ward hL hg law h hj μ hv
  have e₀ := finite_ward hL hg law h (located_zero ∅).1 μ hv
  have hz : avg γ (W 0) (variation Δ v s 0) = 0 := by simp [avg,variation]
  have ht : sourcePair 0 K = 0 := by simp [sourcePair]
  have hu : cross γ (W 0) g μ c (cellWeight a) 0 K = 0 := by simp [cross]
  change avg γ (W 0) (variation Δ v s 0) = rhs γ (W 0) Δ g μ c p (cellWeight a) s 0 K at e₀
  change avg γ (W j) (variation Δ v s j) = rhs γ (W j) Δ g μ c p (cellWeight a) s j K at e
  rw [hz,rhs,ht,hu] at e₀
  rw [e,rhs]
  linarith only [e₀]

end
end ConformalPhi4.Limit
