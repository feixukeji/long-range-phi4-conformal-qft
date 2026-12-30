import ConformalQFT.MeshLift

/-! The finite mesh path is extraction applied to the reblocked
activities on the corresponding subregions. This identity includes
disconnected intermediate sets and the vacuum normalization. -/
namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.StepReg
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

variable {σ n M L : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk}
    {U : ∀ X, BMS.Order.DoubleActivity n σ hσ X}
    {P : ∀ l : Blk, BMS.Order.DoubleActivity n σ hσ {l}}

lemma dimension (ε : ℝ) : (3-2*power ε)/2 = scalingDimension ε := by
  unfold scalingDimension power; ring

def localMark (M L : ℕ) (d c : ℝ) (v : ℕ → Site → ℝ) (g : ℂ) (a : Coefficients)
    (z : ℂ) (W : Finset Blk) (l : Blk) (φ : BMS.Field σ hσ {l}) :=
  z^2 * meshExtractQ (M*L) v g c W φ + z^3 * meshExtractR M L d W a φ

lemma mark_reg (hM : Odd M) (ho : Odd L) (hs : 4 ≤ σ) (d c : ℝ) (v : ℕ → Site → ℝ)
    (g : ℂ) (a : Coefficients) (z : ℂ) (W : Finset Blk) (l : Blk) :
    Reg n (localMark (hσ := hσ) M L d c v g a z W l) :=
  ((Reg.const _).mul (Mesh.extractQ_reg n (hM.mul ho) hs v g c W)).add
    ((Reg.const _).mul (Mesh.extractR_reg n hM ho hs d W a))

theorem display (F : ℝ → ℝ) (ε : ℝ) (ho : Odd L) (k : ℕ) (μ : Measure Sm)
    (u : Input σ hσ) (z : ℂ) (hsupp : SupportedOnPolymers L 0 u.R) :
    let M := L^k
    let d := scalingDimension ε
    let C := Shell.covariance F (power ε) d L k
    let c := Shell.covariance F (power ε) d L (k+1) 0
    let ct := (L:ℝ)^(-(2*d))*c
    let v := added F (power ε) L k
    let gL := scalePower L d 4*u.g
    let mL := scalePower L d 2*u.m
    let a := probes u μ ct
    Represents M L C ct u z U P →
    Step.path F (power ε) ho k μ u z = Counterterm.applyStep (M*L) L gL mL c
      (Occupation.blocked M ho ε μ u.g u.m c U P) (localMark M L d c v gL a z)
      (Step.vacuum M L d c v gL a z) := by
  intro M d C c ct v gL mL a H
  funext Y φ
  by_cases hy : IsPoly L 1 Y
  swap
  · simp only [Step.path,Counterterm.applyStep,if_neg hy]
  simp only [Step.path,dimension,if_pos hy,finiteStep,image_kids ho (i := 0) (nb_lev hy.2),
    Counterterm.applyStep]
  rw [blocked_weight ho (show Odd (L^k) from ho.pow) _ _ _ _ hy.2 φ]
  let S := Occupation.blocked M ho ε μ u.g u.m c U P
  let T := fun X => if hX : X ⊆ Y then S X (restrictField hX φ) else 0
  let w := BMS.Order.Extract.Disk.w (Counterterm.base (M*L) gL mL c) φ
  let k' := fluctStep L μ (kids L (nb Y)) (Step.omitted M ho d u.g u.m ct φ)
    (Step.factorK M ho d C ct u φ z) (Step.factorP M ho d u.g u.m (C 0) ct φ z)
  refine extractStep_local (Z := Y) L (nb Y) w (S := k') (S' := T)
    (Step.counter M L d c v gL a φ z) (Step.vacuum M L d c v gL a z) ?_
  intro X hx
  rw [show T X = _ from dif_pos hx]
  exact inside ho μ hy φ c hsupp H hx

theorem extract_reg (hM : Odd M) (hs : 4 ≤ σ) (g m : ℂ) (c : ℝ)
    (K : ∀ Y : Finset Blk, BMS.Field σ hσ Y → ℂ)
    (F : ∀ (_ : Finset Blk) (l : Blk), BMS.Field σ hσ {l} → ℂ) (E : Blk → ℂ)
    (hk : ∀ Y, Reg n (K Y)) (hf : ∀ W l, Reg n (F W l)) :
    Reg n (Counterterm.applyStep M L g m c K F E Z) := by
  by_cases hz : IsPoly L 1 Z
  swap
  · unfold Counterterm.applyStep
    simp only [if_neg hz]
    exact Reg.const _
  let w := fun l (φ : BMS.Field σ hσ Z) => Complex.exp (Counterterm.base M g m c l φ)
  let k := fun Y (φ : BMS.Field σ hσ Z) => if h : Y ⊆ Z then K Y (restrictField h φ) else 0
  unfold Counterterm.applyStep
  simp only [if_pos hz]
  refine BMS.Order.StepReg.extract_reg n L (nb Z) w k (Counterterm.shift F) E ?_ ?_ ?_
  · intro l
    unfold w Counterterm.base
    by_cases hl : l ∈ Z
    · simp only [dif_pos hl]
      exact ((Mesh.potential_reg n hM hs ∅ g m c).restrict _).neg.exp
    · simp only [dif_neg hl]; exact Reg.const _
  · intro Y
    unfold k
    by_cases hy : Y ⊆ Z
    · simp only [dif_pos hy]
      exact (hk Y).restrict hy
    · simp only [dif_neg hy]; exact Reg.const _
  · intro W l
    unfold Counterterm.shift
    by_cases hl : l ∈ Z
    · simp only [dif_pos hl]
      exact (hf W l).restrict _
    · simp only [dif_neg hl]; exact Reg.const _

end
end ConformalQFT.Lattice.Mesh.Contour
