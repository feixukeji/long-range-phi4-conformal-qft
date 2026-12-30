/-
引理 4.1 与命题 12.1 中的 `D(x,y)`：对径向的协方差 `C₀` 与共形 Killing 场，
`D(x,y) = (σ(x)+σ(y))/2 · [(2Δ + z·∂)C₀](x-y)`。
-/
import ConformalPhi4.WardCut3

open MeasureTheory Filter Topology Set

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Ward1

open Flow.FC

/-- 欧氏内积（`E3` 上的范数是最大值范数）。 -/
def dot (x y : E3) : ℝ := ∑ ν, x ν * y ν

/-- 径向函数：只依赖欧氏长度。 -/
def Radial (f : Sm) : Prop := ∀ x y : E3, dot x x = dot y y → (f : E3 → ℝ) x = (f : E3 → ℝ) y

lemma dir_eq (f : Sm) (z w : E3) : fderiv ℝ (f : E3 → ℝ) z w = ∑ ν, w ν * (pd ν f : E3 → ℝ) z := by
  have h2 : w = ∑ ν, w ν • (Pi.single ν (1 : ℝ) : E3) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h2]
  rw [map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_smul, smul_eq_mul, pd_apply]

/-- 径向函数沿切向的导数为零。 -/
lemma Radial.tangent {f : Sm} (hf : Radial f) {z w : E3} (h0 : dot z w = 0) (h1 : dot w w = dot z z) :
    fderiv ℝ (f : E3 → ℝ) z w = 0 := by
  have hp : HasDerivAt (fun θ : ℝ => Real.cos θ • z + Real.sin θ • w) w 0 := by
    have a := ((Real.hasDerivAt_cos 0).smul_const z).add ((Real.hasDerivAt_sin 0).smul_const w)
    refine a.congr_deriv ?_
    simp
  have hc : (fun θ : ℝ => (f : E3 → ℝ) (Real.cos θ • z + Real.sin θ • w)) = fun _ => (f : E3 → ℝ) z := by
    funext θ
    refine hf _ _ ?_
    have e : dot (Real.cos θ • z + Real.sin θ • w) (Real.cos θ • z + Real.sin θ • w) =
        Real.cos θ ^ 2 * dot z z + 2 * Real.cos θ * Real.sin θ * dot z w + Real.sin θ ^ 2 * dot w w := by
      simp only [dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, h0, h1]
    have := Real.cos_sq_add_sin_sq θ
    linear_combination dot z z * this
  have h2 : HasFDerivAt (f : E3 → ℝ) (fderiv ℝ (f : E3 → ℝ) z) (Real.cos 0 • z + Real.sin 0 • w) := by
    simpa using (sm_diff f z).hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) hp
  rw [show (f : E3 → ℝ) ∘ (fun θ : ℝ => Real.cos θ • z + Real.sin θ • w) = fun _ => (f : E3 → ℝ) z from hc] at h3
  exact h3.unique (hasDerivAt_const 0 _)

/-- `|z|² ∂_w f(z) = (w·z) ∂_z f(z)`。 -/
lemma Radial.dir {f : Sm} (hf : Radial f) (z w : E3) :
    dot z z * fderiv ℝ (f : E3 → ℝ) z w = dot w z * fderiv ℝ (f : E3 → ℝ) z z := by
  by_cases hz : dot z z = 0
  · have hz' : z = 0 := by
      funext i
      have : ∀ ν ∈ Finset.univ, z ν * z ν = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun ν _ => mul_self_nonneg (z ν)).1 hz
      exact mul_self_eq_zero.1 (this i (Finset.mem_univ i))
    rw [hz', map_zero]; simp [dot]
  have hzp : 0 < dot z z := lt_of_le_of_ne (Finset.sum_nonneg fun ν _ => mul_self_nonneg _) (Ne.symm hz)
  set w' : E3 := dot z z • w - dot w z • z with hw'
  have h0 : dot z w' = 0 := by
    simp only [hw', dot, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have key : fderiv ℝ (f : E3 → ℝ) z w' = 0 := by
    by_cases hw0 : dot w' w' = 0
    · have : w' = 0 := by
        funext i
        have : ∀ ν ∈ Finset.univ, w' ν * w' ν = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun ν _ => mul_self_nonneg (w' ν)).1 hw0
        exact mul_self_eq_zero.1 (this i (Finset.mem_univ i))
      rw [this, map_zero]
    · have hwp : 0 < dot w' w' := lt_of_le_of_ne (Finset.sum_nonneg fun ν _ => mul_self_nonneg _) (Ne.symm hw0)
      set c := Real.sqrt (dot z z / dot w' w') with hc
      have hc0 : 0 < c := Real.sqrt_pos.2 (div_pos hzp hwp)
      have hc2 : c ^ 2 = dot z z / dot w' w' := Real.sq_sqrt (div_pos hzp hwp).le
      have h1 := hf.tangent (z := z) (w := c • w')
        (by have : dot z (c • w') = c * dot z w' := by simp only [dot, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring
            rw [this, h0, mul_zero])
        (by have : dot (c • w') (c • w') = c ^ 2 * dot w' w' := by simp only [dot, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring
            rw [this, hc2]; field_simp)
      rw [map_smul, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left hc0.ne'
  rw [hw', map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at key
  linarith

variable {ξ : Fin 3 → E3 → ℝ} {σ : E3 → ℝ} {C₀ : Sm} {Δ : ℝ}

/-- `(2Δ + z·∂) C₀`。 -/
noncomputable def eul (Δ : ℝ) (C₀ : Sm) (z : E3) : ℝ := 2 * Δ * (C₀ : E3 → ℝ) z + ∑ ν, z ν * (pd ν C₀ : E3 → ℝ) z

/-- **引理 4.1。** 若 `(ξ(x)-ξ(y))·(x-y) = (σ(x)+σ(y))/2 |x-y|²`，则 `D(x,y) = (σ(x)+σ(y))/2 · [(2Δ+z∂)C₀](x-y)`。 -/
theorem DD_conf (hr : Radial C₀) {x y : E3} (hc : ∑ ν, (ξ ν x - ξ ν y) * (x ν - y ν) = (σ x + σ y) / 2 * dot (x - y) (x - y)) :
    DD ξ (fun x => Δ * σ x) C₀ x y = (σ x + σ y) / 2 * eul Δ C₀ (x - y) := by
  have hneg : ∀ z : E3, (C₀ : E3 → ℝ) (-z) = (C₀ : E3 → ℝ) z := fun z => hr _ _ (by simp [dot])
  have hodd : ∀ ν (z : E3), (pd ν C₀ : E3 → ℝ) (-z) = -(pd ν C₀ : E3 → ℝ) z := by
    intro ν z
    have h1 : HasFDerivAt (fun x => (C₀ : E3 → ℝ) (-x)) ((fderiv ℝ (C₀ : E3 → ℝ) (-z)).comp (-ContinuousLinearMap.id ℝ E3)) z :=
      ((sm_diff C₀ (-z)).hasFDerivAt).comp z (hasFDerivAt_id z).neg
    have h2 : (fun x => (C₀ : E3 → ℝ) (-x)) = (C₀ : E3 → ℝ) := funext hneg
    rw [h2] at h1
    rw [pd_apply, pd_apply, h1.fderiv]
    simp
  set z := x - y with hz
  have hyx : y - x = -z := by rw [hz]; abel
  have e1 : DD ξ (fun x => Δ * σ x) C₀ x y = (∑ ν, (ξ ν x - ξ ν y) * (pd ν C₀ : E3 → ℝ) z) + Δ * (σ x + σ y) * (C₀ : E3 → ℝ) z := by
    simp only [DD, KK_apply]
    rw [← hz, hyx]
    simp only [hodd, hneg, Fin.sum_univ_three]; ring
  set w : E3 := fun ν => ξ ν x - ξ ν y with hw
  have h3 : ∑ ν, (ξ ν x - ξ ν y) * (pd ν C₀ : E3 → ℝ) z = fderiv ℝ (C₀ : E3 → ℝ) z w := (dir_eq C₀ z w).symm
  have h4 : ∑ ν, z ν * (pd ν C₀ : E3 → ℝ) z = fderiv ℝ (C₀ : E3 → ℝ) z z := (dir_eq C₀ z z).symm
  have h5 : dot w z = (σ x + σ y) / 2 * dot z z := hc
  have h6 : fderiv ℝ (C₀ : E3 → ℝ) z w = (σ x + σ y) / 2 * fderiv ℝ (C₀ : E3 → ℝ) z z := by
    by_cases h0 : dot z z = 0
    · have hz' : z = 0 := by
        funext i
        have : ∀ ν ∈ Finset.univ, z ν * z ν = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun ν _ => mul_self_nonneg (z ν)).1 h0
        exact mul_self_eq_zero.1 (this i (Finset.mem_univ i))
      have hd : fderiv ℝ (C₀ : E3 → ℝ) z = 0 := by
        rw [hz']
        ext v
        have a := dir_eq C₀ 0 v
        have b : ∀ ν, (pd ν C₀ : E3 → ℝ) 0 = 0 := fun ν => by
          have := hodd ν 0
          rw [neg_zero] at this; linarith
        rw [a]; simp [b]
      rw [hd]; simp
    · have h7 := hr.dir z w
      rw [h5] at h7
      have : dot z z * fderiv ℝ (C₀ : E3 → ℝ) z w = dot z z * ((σ x + σ y) / 2 * fderiv ℝ (C₀ : E3 → ℝ) z z) := by rw [h7]; ring
      exact mul_left_cancel₀ h0 this
  rw [e1, h3, h6, eul, h4]; ring

/-- 伸缩 `ξ = x`，`σ = 1`。 -/
lemma conf_dil (x y : E3) : ∑ ν, (x ν - y ν) * (x ν - y ν) = ((1 : ℝ) + 1) / 2 * dot (x - y) (x - y) := by
  simp only [dot, Fin.sum_univ_three, Pi.sub_apply]; ring

/-- 特殊共形变换 `ξ_b(x) = 2(b·x)x - |x|²b`，`σ = 2 b·x`。 -/
lemma conf_sct (b x y : E3) : ∑ ν, ((2 * dot b x * x ν - dot x x * b ν) - (2 * dot b y * y ν - dot y y * b ν)) * (x ν - y ν) =
    (2 * dot b x + 2 * dot b y) / 2 * dot (x - y) (x - y) := by
  simp only [dot, Fin.sum_univ_three, Pi.sub_apply]; ring

end Ward1

end ConformalPhi4
