import ConformalQFT.MeshLine
import ConformalQFT.MeshTwin
import ConformalPhi4.BMS.AnalyticFluctuation

/-! Along an affine input line the two fine factors are entire for each
sample. Their joint norms give a common majorant on the parameter set. -/

namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Order.Line
open scoped ENNReal
open private double_node block_dom from ConformalQFT.MeshTwin
open private BMS.Order.Line.joint_majorant from ConformalPhi4.BMS.AnalyticProduct

private lemma controlled_of_size {n σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
    {h κ α B : ℝ} {U : Set ℂ} (hk : 0 < κ) (hB : 0 ≤ B)
    (f : ℂ → Joint.Kernel σ hσ X) (ψ : BMS.Field σ hσ X)
    (hd : ∀ ζ : Sm, Differentiable ℂ (fun z => f z (restrictSmooth σ hσ X ζ) ψ))
    (hm : ∀ z ∈ U, Measurable (fun ζ : Sm => f z (restrictSmooth σ hσ X ζ) ψ))
    (hf : ∀ z ∈ U, BMS.Order.Fluct.size false n h κ α (f z) ≤ ENNReal.ofReal B) :
    Controlled U σ hσ X κ α (fun z ζ => f z (restrictSmooth σ hσ X ζ) ψ) := by
  refine ⟨hd, hm, B * largeReg (3*κ) ψ, mul_nonneg hB (Real.exp_pos _).le, ?_⟩
  intro z hz ζ
  let ξ := restrictSmooth σ hσ X ζ
  have hj := (BMS.Order.Fluct.jet_size false n h κ α (f z) ξ ψ).trans
    (mul_le_mul_of_nonneg_right (hf z hz) zero_le)
  have hv := (BMS.Order.Line.value_le _ _ _).trans hj
  rw [← ENNReal.ofReal_mul hB] at hv
  rw [mul_assoc]
  exact ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB (BMS.Order.Fluct.reg_pos ..).le)).mp hv).trans
    (mul_le_mul_of_nonneg_left (BMS.Order.Line.joint_majorant hk α ξ ψ) hB)

theorem line_control {n M L σ : ℕ} {hσ : 2 ≤ σ} {h κ α b d : ℝ} {C : Site → ℝ}
    {Z : Finset Blk} (ho : Odd L) (hk : 0 < κ) (hh : 0 < h) (hz : IsPoly L 1 Z)
    (φ : BMS.Field σ hσ Z) (u v : Input σ hσ) {U : Set ℂ} {B : ℝ} (hB : 0 ≤ B)
    (had : ∀ z ∈ U, Admits n M L h κ α C b (u.line v z))
    (hb : ∀ z ∈ U, inputSum false n M L h κ α C b (u.line v z) 1 ≤ ENNReal.ofReal B) :
    (∀ X, Controlled U σ hσ X κ α (fun z => Mesh.Step.factorK M ho d C b (u.line v z) φ 1 X)) ∧
    ∀ x, Controlled U σ hσ {x} κ α (fun z =>
      Mesh.Step.factorP M ho d (u.line v z).g (u.line v z).m (C 0) b φ 1 x) := by
  constructor
  · intro X
    unfold Mesh.Step.factorK
    by_cases hx : ∀ x ∈ X, up (L := L) x ∈ Z
    swap
    · simp only [dif_neg hx]
      exact controlled_zero ..
    simp only [dif_pos hx]
    let ψ := shrinkField ho d hx φ
    refine controlled_of_size (n := n) (h := h) hk hB
      (fun z => doubleActivity M L C b (u.line v z) 1 X) ψ ?_ ?_ ?_
    · intro ζ
      simp only [double_one]
      exact Mesh.activity_entire M L 0 C u v X _
    · exact fun z hz' => (double_node hk hh (had z hz') ψ 1).meas 1
    · intro z hz'
      by_cases hp : IsPoly L 0 X
      · have hs := hb z hz'
        unfold inputSum at hs
        exact (le_polymerNorm ho.pos le_rfl hp _).trans (le_self_add.trans hs)
      · obtain ⟨K, V, hrep, ha⟩ := had z hz' 1
        rw [show doubleActivity M L C b (u.line v z) 1 X = fun ξ χ => K X ξ χ from
          funext fun ξ => (hrep.1 X ξ).symm]
        exact (ha.zero false h X hp).trans_le zero_le
  · intro x
    unfold Mesh.Step.factorP
    by_cases hx : up (L := L) x ∈ Z
    swap
    · simp only [dif_neg hx]
      exact controlled_zero ..
    simp only [dif_pos hx]
    have hl : x.lev = 0 := Nat.succ.inj (hz.2 _ hx)
    let ψ := Mesh.Step.pull ho d φ hx
    refine controlled_of_size (n := n) (h := h) hk hB
      (fun z => Mesh.single M (u.line v z).g (u.line v z).m (C 0) b 1) ψ ?_ ?_ ?_
    · intro ζ z
      simp only [Mesh.single_one, localDifference]
      have hg : DifferentiableAt ℂ (fun w => (u.line v w).g) z := by simp only [Input.line]; fun_prop
      have hm : DifferentiableAt ℂ (fun w => (u.line v w).m) z := by simp only [Input.line]; fun_prop
      exact (Mesh.potential_diff hg hm M ∅ (C 0) _).neg.cexp.sub
        (Mesh.potential_diff hg hm M ∅ b ψ).neg.cexp
    · exact fun z hz' => (block_dom hk hh (had z hz') hl ψ).meas 1
    · intro z hz'
      have hs := hb z hz'
      unfold inputSum at hs
      exact (le_iSup (fun l : {l : Blk // l.lev = 0} =>
        BMS.Order.Fluct.size false n h κ α (Mesh.single (hσ := hσ) (x := l.val)
          M (u.line v z).g (u.line v z).m (C 0) b 1)) ⟨x, hl⟩).trans (le_add_self.trans hs)

end ConformalQFT.Lattice.Mesh.Contour
