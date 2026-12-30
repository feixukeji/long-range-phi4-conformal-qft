import ConformalPhi4.Limit.MovedIntegral

/-! 移动方向 k 的二阶变分。每个固定方向最终位于基本胞腔内。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Ward1 (BC UM Jf Vf Gf V1 v1 v2)
variable {Q : Measure Sm} [IsProbabilityMeasure Q] {C k : Sm} {j χ : E3 → ℝ} {g μ c : ℝ}

def tensor (k : Sm) (x y : E3) := (k : E3 → ℝ) x * (k : E3 → ℝ) y
def firstDir (g μ c : ℝ) (k φ : Sm) :=
  ∫ x, (k : E3 → ℝ) x * v1 g μ c ((φ : E3 → ℝ) x)

lemma tensor_cont (k : Sm) : Continuous (Function.uncurry (tensor k)) :=
  ((sm_cont k).comp continuous_fst).mul ((sm_cont k).comp continuous_snd)

lemma tensor_compact (hk : Cs k) : HasCompactSupport (Function.uncurry (tensor k)) := by
  refine HasCompactSupport.intro (hk.isCompact.prod hk.isCompact) fun p hp =>
    by_contra fun h => hp ⟨subset_tsupport _ (left_ne_zero_of_mul h),
      subset_tsupport _ (right_ne_zero_of_mul h)⟩

lemma firstDir_eq (g μ c : ℝ) (hs : ∀ x, (k : E3 → ℝ) x ≠ 0 → χ x = 1) (φ : Sm) :
    V1 χ g μ c φ k = firstDir g μ c k φ := by
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  by_cases hx : (k : E3 → ℝ) x = 0
  · rw [hx,mul_zero,mul_zero,zero_mul]
  rw [hs _ hx,one_mul,mul_comm]

lemma quadraticDir_eq (g μ c : ℝ) (hs : ∀ x, (k : E3 → ℝ) x ≠ 0 → χ x = 1) (φ : Sm) :
    2 * quadraticDir g μ c χ k φ = diagonalV g μ c (fun x => tensor k x x) φ := by
  rw [quadraticDir,diagonalV,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [tensor]
  by_cases hx : (k : E3 → ℝ) x = 0
  · simp [hx]
  rw [hs _ hx]; ring

lemma pairV_tensor (g μ c : ℝ) (k φ : Sm) :
    pairV g μ c 1 (tensor k) φ = firstDir g μ c k φ ^ 2 := by
  rw [pairV,firstDir,sq,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.one_apply,one_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [tensor]; ring

lemma sourcePair_tensor (j : E3 → ℝ) (k : Sm) : sourcePair j (tensor k) = Jf j k ^ 2 := by
  rw [sourcePair,Jf,sq,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [tensor]; ring

lemma cross_tensor {w : Sm → ℝ} (hw : UM Q (fun φ _ => w φ)) (h : Ward1.GF Q id C)
    (g μ c : ℝ) (j : E3 → ℝ) (hk : Cs k) :
    cross Q w g μ c 1 j (tensor k) = Jf j k * avg Q w (firstDir g μ c k) := by
  have he : avg Q w (firstDir g μ c k) =
      ∫ x, (k : E3 → ℝ) x * avg Q w (fun φ => v1 g μ c ((φ : E3 → ℝ) x)) :=
    avg_single hw (Ward1.um_v1 h) (BC.ofCont (sm_cont _) hk)
  rw [cross,Jf,he,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.one_apply,one_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [tensor]; ring

def secondRatio (Q : Measure Sm) (w : Sm → ℝ) (k : Sm) :=
  deriv (deriv (moved Q w k)) 0 / moved Q w k 0

lemma rank_variation (h : Ward1.GF Q id C) (hj : BC j) (hχ : BC χ) (h₀ : ∀ y, 0 ≤ χ y)
    (hg : 0 < g) (μ c : ℝ) (hk : Cs k) (hs : ∀ x, (k : E3 → ℝ) x ≠ 0 → χ x = 1) :
    let w := Gf j χ g μ c
    secondRatio Q w k = sourcePair j (tensor k) - 2 * cross Q w g μ c 1 j (tensor k) +
      avg Q w (pairV g μ c 1 (tensor k)) - avg Q w (diagonalV g μ c (fun x => tensor k x x)) := by
  intro w
  have hw : UM Q (fun φ _ => w φ) := Ward1.um_G h hj hχ h₀ hg
  have hi : Integrable w Q := hw.integrable 0
  have hz : 0 < ∫ φ, w φ ∂Q := integral_exp_pos hi
  obtain ⟨h1,h2,_⟩ := coefficients_um h hχ h₀ g μ c j hk
  let U := firstDir g μ c k
  have hU : UM Q (fun φ _ => U φ) := by
    refine ((UM.const (Jf j k)).sub h1).congr fun φ _ => ?_
    simp only [directionOne,firstDir_eq _ _ _ hs,sub_sub_cancel]
    rfl
  let V := diagonalV g μ c (fun x => tensor k x x)
  have hV : UM Q (fun φ _ => V φ) := (UM.const_mul h2 2).congr fun φ _ =>
    (quadraticDir_eq g μ c hs φ).symm
  have i₁ : Integrable (fun φ => w φ * U φ) Q := (hw.mul hU).integrable 0
  have i₂ : Integrable (fun φ => w φ * U φ ^ 2) Q := (hw.mul (hU.pow 2)).integrable 0
  have i₃ : Integrable (fun φ => w φ * V φ) Q := (hw.mul hV).integrable 0
  let a := Jf j k
  have hv : (∫ φ, w φ * varied g μ c χ j k φ ∂Q) =
      (a^2 * (∫ φ, w φ ∂Q) - 2*a * (∫ φ, w φ * U φ ∂Q) + (∫ φ, w φ * U φ ^ 2 ∂Q)) -
        ∫ φ, w φ * V φ ∂Q := by
    rw [← integral_const_mul,← integral_const_mul (2*a),
      ← integral_sub (hi.const_mul (a^2)) (i₁.const_mul (2*a))]
    have h' : Integrable (fun φ => a^2*w φ - 2*a*(w φ * U φ)) Q :=
      (hi.const_mul _).sub (i₁.const_mul _)
    rw [← integral_add h' i₂]
    have h'' : Integrable (fun φ => a^2*w φ - 2*a*(w φ * U φ) + w φ * U φ ^ 2) Q := h'.add i₂
    rw [← integral_sub h'' i₃]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only [varied,directionOne,a,U,V]
    rw [firstDir_eq _ _ _ hs,quadraticDir_eq _ _ _ hs]; ring
  have hd : deriv (deriv (moved Q w k)) 0 = ∫ φ, w φ * varied g μ c χ j k φ ∂Q :=
    (moved_twice h hj hχ h₀ hg μ c hk).2.2.deriv
  have he : moved Q w k 0 = ∫ φ, w φ ∂Q := by simp [moved]
  rw [secondRatio,hd,hv,he,sourcePair_tensor,cross_tensor hw h _ _ _ _ hk,
    funext (pairV_tensor g μ c k)]
  unfold avg
  unfold U V a
  field_simp

end
end ConformalPhi4.Limit
