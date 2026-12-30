import ConformalQFT.MeshLine
import ConformalQFT.MeshFinalQ
import ConformalPhi4.BMS.AnalyticFluctuation

/-! Differentiation in the interaction coordinates. All the sums over
mesh sites are finite. In the Gaussian integration the majorant is
formed on the occupied fine set, before extraction. -/
namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.Line
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6200

variable {M L σ : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk} {U : Set ℂ} {z : ℂ}
    {d c κ α : ℝ} {g : ℂ → ℂ} {a : ℂ → Coefficients}

lemma line_counter (hg : DifferentiableAt ℂ g z)
    (ha : ∀ X, IsPoly L 0 X → ∀ j, DifferentiableAt ℂ (fun y => a y X j) z)
    (w : ℕ → Site → ℝ) (φ : BMS.Field σ hσ Z) (W : Finset Blk) (l : Blk) :
    DifferentiableAt ℂ (fun y => Step.counter M L d c w (g y) (a y) φ 1 W l) z := by
  by_cases hl : l ∈ Z
  swap
  · simp only [Step.counter,dif_neg hl]
    exact differentiableAt_const _
  simp only [Step.counter,dif_pos hl,one_pow,one_mul]
  refine DifferentiableAt.add ?_ ?_
  · unfold meshExtractQ qVacuum onsite
    fun_prop
  · unfold meshExtractR
    refine DifferentiableAt.fun_sum fun X hx => DifferentiableAt.fun_sum fun x _ => ?_
    have h := ha X (mem_filter.mp hx).2.1
    unfold extractionValue extractionPolynomial
    dsimp only
    fun_prop

lemma line_vacuum (hg : DifferentiableAt ℂ g z)
    (ha : ∀ X, IsPoly L 0 X → ∀ j, DifferentiableAt ℂ (fun y => a y X j) z)
    (w : ℕ → Site → ℝ) (l : Blk) :
    DifferentiableAt ℂ (fun y => Step.vacuum M L d c w (g y) (a y) 1 l) z := by
  simp only [Step.vacuum,one_pow,one_mul]
  refine DifferentiableAt.fun_sum fun W _ => DifferentiableAt.add ?_ ?_
  · unfold qVacuum
    fun_prop
  · unfold rVacuum
    refine DifferentiableAt.fun_sum fun X hx => DifferentiableAt.fun_sum fun _ _ => ?_
    have h := ha X (mem_filter.mp hx).2.1
    unfold wickConstant
    exact ((h 5).add ((h 1).const_mul _)).add ((h 0).const_mul _)

theorem path_diff (F : ℝ → ℝ) (ε : ℝ) (ho : Odd L) (k : ℕ) (P : Measure Sm)
    (u v : Input σ hσ) (hU : IsOpen U) (hz : z ∈ U) (hZ : IsPoly L 1 Z) (φ : BMS.Field σ hσ Z)
    (ha : ∀ X, IsPoly L 0 X → ∀ j,
      DifferentiableAt ℂ (fun y => probes (u.line v y) P (ct F ε L k) X j) z)
    (hi : ∀ Y : Finset Blk, (∀ x ∈ Y, x.lev = 0) →
      Integrable (fun ζ => fluctReg (3*κ) α (restrictSmooth σ hσ Y ζ)) P)
    (hk : ∀ X, Controlled U σ hσ X κ α (fun y => Step.factorK (L^k) ho (scalingDimension ε)
      (cov F ε L k) (ct F ε L k) (u.line v y) φ 1 X))
    (hp : ∀ x, Controlled U σ hσ {x} κ α (fun y => Step.factorP (L^k) ho (scalingDimension ε)
      (u.line v y).g (u.line v y).m (cov F ε L k 0) (ct F ε L k) φ 1 x)) :
    DifferentiableAt ℂ (fun y => Step.path F (power ε) ho k P (u.line v y) 1 Z φ) z := by
  let Δ := scalingDimension ε
  let Λ := kids L (nb Z)
  let b := ct F ε L k
  let C := cov F ε L k
  let c := cov F ε L (k+1) 0
  let A := fun y => probes (u.line v y) P b
  let g := fun y => scalePower L Δ 4*(u.line v y).g
  let w := added F (power ε) L k
  let W := fun y => Step.omitted (L^k) ho Δ (u.line v y).g (u.line v y).m b φ
  let K := fun y => Step.factorK (L^k) ho Δ C b (u.line v y) φ 1
  let V := fun y => Step.factorP (L^k) ho Δ (u.line v y).g (u.line v y).m (C 0) b φ 1
  let G := fun y => Step.counter (L^k) L Δ c w (g y) (A y) φ 1
  let E := fun y => Step.vacuum (L^k) L Δ c w (g y) (A y) 1
  have he (y : ℂ) : Step.path F (power ε) ho k P (u.line v y) 1 Z φ =
      extractStep L (nb Z) (blockedWeight L Λ (W y)) (fluctStep L P Λ (W y) (K y) (V y))
        (G y) (E y) Z := by
    simp only [Step.path,dimension,if_pos hZ,finiteStep,image_kids ho (i := 0) (nb_lev hZ.2)]
    rfl
  have hg : DifferentiableAt ℂ g z := by simp only [g,Input.line]; fun_prop
  have hw (x) : DifferentiableAt ℂ (fun y => W y x) z := by
    by_cases hx : up (L := L) x ∈ Z
    · simp only [W,Step.omitted,dif_pos hx,Input.line]
      exact (potential_diff (by fun_prop) (by fun_prop) _ _ _ _).neg.cexp
    · simp only [W,Step.omitted,dif_neg hx]
      exact differentiableAt_const _
  rw [funext he]
  refine extract_diff L (nb Z) (fun y => blockedWeight L Λ (W y))
    (fun y => fluctStep L P Λ (W y) (K y) (V y)) G E Z ?_
    (fluct_diff (k := K) (p := V) (b := W) ho hZ.2 hk hp hi hU hz hw)
    (line_counter (a := A) hg ha w φ) (line_vacuum (a := A) hg ha w)
  exact fun i => DifferentiableAt.fun_finsetProd fun x _ => hw x

theorem terminal_diff (F : ℝ → ℝ) (s : ℝ) (ho : Odd L) (k : ℕ) (P : Measure Sm)
    (u v : Input σ hσ) (φ : BMS.Field σ hσ Z) :
    let out := fun y => meshStep F s ho k P (u.line v y)
    DifferentiableAt ℂ (fun y => (out y).g) z → DifferentiableAt ℂ (fun y => (out y).m) z →
    DifferentiableAt ℂ (fun y => terminal F s ho k P (u.line v y) Z φ) z := by
  intro out hg hm
  have hw (p r) : DifferentiableAt ℂ (fun y => (out y).w p r) z := by
    simp only [out,meshStep,transferKernel,Input.line,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  exact (q_diff (w := fun y => (out y).w) hg hw _ _ _ _ φ).mul
    (potential_diff hg hm _ ∅ _ φ).neg.cexp

end
end ConformalQFT.Lattice.Mesh.Contour
