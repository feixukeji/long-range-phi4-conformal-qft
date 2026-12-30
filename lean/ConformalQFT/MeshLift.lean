import ConformalQFT.MeshContourInput
import ConformalQFT.MeshBlocked
import ConformalQFT.MeshExtractBound
import ConformalPhi4.WardLocalCorner

/-! Realize the two interpolated factors in the arbitrary-order activity
space, and identify the local reblocking sum on each coarse subregion. -/
namespace ConformalQFT.Lattice.Mesh.Contour
open Finset MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.Interpolation BMS.Order.StepReg
open scoped ENNReal ContDiff
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500

variable {n M L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk}
    {ε h κ α b B : ℝ} {u : Input σ hσ} {C : Site → ℝ} {z : ℂ}
    {U : ∀ X, BMS.Order.DoubleActivity n σ hσ X}
    {P : ∀ l : Blk, BMS.Order.DoubleActivity n σ hσ {l}}

def Represents (M L : ℕ) (C : Site → ℝ) (b : ℝ) (u : Input σ hσ) (z : ℂ)
    (U : ∀ X, BMS.Order.DoubleActivity n σ hσ X)
    (P : ∀ l : Blk, BMS.Order.DoubleActivity n σ hσ {l}) :=
  (∀ X ζ, (U X ζ).toFun = doubleActivity M L C b u z X ζ) ∧
  (∀ l ζ, (P l ζ).toFun = Mesh.single M u.g u.m (C 0) b z ζ)

lemma total_eq (H : Represents M L C b u z U P) (star : Bool) (h κ α : ℝ) :
    BMS.Order.Fluct.total star L h κ α U P = Contour.inputSum star n M L h κ α C b u z := by
  unfold BMS.Order.Fluct.total BMS.Order.Fluct.kSize BMS.Order.Fluct.pSize Contour.inputSum
  simp only [H.1,H.2]

lemma double_support (hsupp : SupportedOnPolymers L 0 u.R) (X : Finset Blk)
    (hx : ¬ IsPoly L 0 X) (ζ φ : BMS.Field σ hσ X) :
    doubleActivity M L C b u z X ζ φ = 0 := by
  simp [doubleActivity,Input.activity,Q.weighted,meshQ,hx,hsupp X hx]

lemma single_meas (hM : Odd M) (hs : 4 ≤ σ) (g m z : ℂ) (b b' : ℝ)
    {l : Blk} (φ : BMS.Field σ hσ {l}) :
    Measurable (fun ζ : Sm => Mesh.single M g m b b' z (restrictSmooth σ hσ {l} ζ) φ) := by
  have hv (g m : ℂ) (c : ℝ) := read_meas (Mesh.potential_reg 1 hM hs ∅ g m c) φ
  unfold Mesh.single localDifference
  dsimp only
  fun_prop

theorem build (hM : Odd M) (hs : 4 ≤ σ) (hl : 1 ≤ L) (hB : 1 ≤ B)
    (hw : KernelBound M B u.w) (hc : Mesh.CovBound M B C)
    (hsupp : SupportedOnPolymers L 0 u.R) (hreg : ∀ X, IsPoly L 0 X → Reg n (u.R X))
    (hfin : Contour.inputSum false n M L h κ α C b u z ≠ ⊤) :
    ∃ U : ∀ X, BMS.Order.DoubleActivity n σ hσ X,
    ∃ P : ∀ l : Blk, BMS.Order.DoubleActivity n σ hσ {l},
      Represents M L C b u z U P ∧ BMS.Order.Fluct.Admissible L h κ α U P := by
  have hR (X : Finset Blk) : Reg n (u.R X) := by
    by_cases hp : IsPoly L 0 X
    · exact hreg X hp
    rw [funext (hsupp X hp)]
    exact Reg.const _
  have hd (X) (ζ : BMS.Field σ hσ X) : Reg n (doubleActivity M L C b u z X ζ) := by
    rw [double_eq]
    exact (Contour.quad_reg hM hs hl hB hw hc z b ζ).add ((Reg.const _).mul ((hR X).shift ζ))
  have hp (l) (ζ : BMS.Field σ hσ {l}) :=
    Mesh.single_reg n hM hs u.g u.m (C 0) b z ζ
  let U := fun X ζ => (hd X ζ).choose
  let P := fun l ζ => (hp l ζ).choose
  have H : Represents M L C b u z U P :=
    ⟨fun X ζ => (hd X ζ).choose_spec,fun l ζ => (hp l ζ).choose_spec⟩
  rw [← total_eq H] at hfin
  obtain ⟨h₁,h₂⟩ := ENNReal.add_ne_top.mp hfin
  refine ⟨U,P,H,fun X hx ζ φ => ?_,fun X _ φ => ?_,fun l _ φ => ?_,?_,?_⟩
  · rw [H.1]
    exact double_support hsupp X hx ζ φ
  · simp only [H.1]
    have hq : Reg n (meshQ (hσ := hσ) (X := X) M L 0 u.g C u.w) :=
      Q.activity n hM hl 0 (trace_bound_uniform hs) hB hw hc u.g
    have hi := read_meas ((hq.mul (Mesh.potential_reg n hM hs ∅ u.g u.m (C 0)).neg.exp).add
      (hR X)) φ
    have hu := read_meas hq φ
    have hact : Measurable (fun ζ : Sm => u.activity M L 0 C X (restrictSmooth σ hσ X ζ + φ)) := hi
    unfold doubleActivity
    dsimp only
    fun_prop
  · simp only [H.2]
    exact Contour.single_meas hM hs _ _ _ _ _ φ
  · exact fun Y hy => ne_top_of_le_ne_top h₁ (le_polymerNorm hl le_rfl hy _)
  · exact fun l hl => ne_top_of_le_ne_top h₂ (le_iSup (fun x : {x : Blk // x.lev = 0} =>
      BMS.Order.Fluct.size false n h κ α (fun ζ φ => P x.val ζ φ)) ⟨l,hl⟩)

lemma blocked_weight (ho : Odd L) (hM : Odd M) (d c : ℝ) (g m : ℂ)
    (hz : ∀ x ∈ Z, x.lev = 1) (φ : BMS.Field σ hσ Z) :
    blockedWeight L (kids L (nb Z)) (Step.omitted M ho d g m ((L:ℝ)^(-(2*d))*c) φ) =
      BMS.Order.Extract.Disk.w (Counterterm.base (M*L) (scalePower L d 4*g)
        (scalePower L d 2*m) c) φ := by
  funext l
  unfold blockedWeight BMS.Order.Extract.Disk.w Counterterm.base
  by_cases hl : l ∈ Z
  swap
  · rw [dif_neg hl,Complex.exp_zero]
    refine prod_eq_one fun x h => ?_
    exact dif_neg (by rwa [(mem_filter.mp h).2] : up (L := L) x ∉ Z)
  rw [dif_pos hl]
  have hm : (kids L (nb Z)).filter (fun x => up (L := L) x = l) = kids L {l} := by
    ext x
    rw [mem_filter,mem_kids ho (i := 0) (nb_lev hz),Bulk.kids_one ho (hz _ hl)]
    exact ⟨And.right,fun h => ⟨h.symm ▸ self_nb _ hl,h⟩⟩
  rw [hm,← Step.weight_total ho hM d g m c _ (by simpa using hz _ hl)]
  refine prod_congr rfl fun x h => ?_
  have hx := (Bulk.kids_one ho (hz _ hl)).mp h
  rw [Step.omitted,Step.omitted,dif_pos (hx.symm ▸ hl),dif_pos (mem_singleton.mpr hx)]
  rfl

lemma inside (ho : Odd L) (μ : Measure Sm) (hz : IsPoly L 1 Z) (φ : BMS.Field σ hσ Z)
    (c : ℝ) (hsupp : SupportedOnPolymers L 0 u.R)
    (H : Represents M L C ((L:ℝ)^(-(2*scalingDimension ε))*c) u z U P) (hx : X ⊆ Z) :
    let d := scalingDimension ε
    let ct := (L:ℝ)^(-(2*d))*c
    fluctStep L μ (kids L (nb Z)) (Step.omitted M ho d u.g u.m ct φ)
      (Step.factorK M ho d C ct u φ z) (Step.factorP M ho d u.g u.m (C 0) ct φ z) X =
        Occupation.blocked M ho ε μ u.g u.m c U P X (restrictField hx φ) := by
  intro d ct
  by_cases hp : IsPoly L 1 X
  · rw [Occupation.blocked,if_pos hp]
    change _ = fluctStep L μ (kids L (nb X)) (Step.omitted M ho d u.g u.m ct (restrictField hx φ))
      (fun Y ζ => if h : ∀ x ∈ Y, up (L := L) x ∈ X then
        U Y (restrictSmooth σ hσ Y ζ) (shrinkField ho d h (restrictField hx φ)) else 0)
      (fun x ζ => if h : up (L := L) x ∈ X then
        P x (restrictSmooth σ hσ {x} ζ) (Step.pull ho d (restrictField hx φ) h) else 0) X
    refine fluctuation_local ho (nb_lev hz.2) (hx.trans (self_nb _)) μ ?_ ?_ ?_
    · intro x hu
      rw [Step.omitted,Step.omitted,dif_pos (hx hu),dif_pos hu]
      rfl
    · intro Y hy
      funext ζ
      rw [Step.factorK,dif_pos (fun _ h => hx (hy _ h)),dif_pos hy,H.1]
      rfl
    · intro x hu
      funext ζ
      rw [Step.factorP,dif_pos (hx hu),dif_pos hu,H.2]
      rfl
  · rw [Occupation.blocked,if_neg hp]
    refine fluctuation_disconnected ho _ _ _ _ _ ?_ (fun h => hp ⟨h,fun _ hm => hz.2 _ (hx hm)⟩)
    intro Y hn
    funext ζ
    unfold Step.factorK
    split
    · exact double_support hsupp Y (fun h => hn h.1) _ _
    · rfl

end
end ConformalQFT.Lattice.Mesh.Contour
