import ConformalPhi4.WardBlockSeedLift

/-! For the derivative of the activity it suffices to have a root
norm estimate and agreement on fixed polymers. Its values on winding
polymers need not vanish. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
local instance (priority := high) shareSiteEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _

variable {u : Activities a} {b : ℝ} {w : Sequence} {k : Data A} (hy : y.lev = 0)

def weightedRoot (y : Blk) (w : Sequence) : Sequence :=
  fun a _ Y φ => if residue a y ∈ Y then ((Y.card:ℝ)⁻¹:ℝ) • w a Y φ else 0

lemma weightedRoot_bound (hu : NormBound A P.κ u b) (y : Blk) :
    NormBound A P.κ (fun Y φ => if residue a y ∈ Y then
      ((Y.card:ℝ)⁻¹:ℝ) • u Y φ else 0) b := by
  obtain ⟨hl,hs,t,ht,hr,hb⟩ := hu
  refine ⟨?_,fun Y hy => ?_,t,ht,hr,fun Y => ?_⟩
  · apply local_of_parametric
    intro β _ f Y hf
    by_cases h : residue a y ∈ Y
    · simp only [if_pos h]; exact (hl.eval hf).const_smul ((Y.card:ℝ)⁻¹)
    simp [h]
  · funext φ; simp [hs Y hy]
  by_cases h : residue a y ∈ Y
  · simp only [if_pos h,Complex.real_smul]
    refine ((hb Y).smul _).mono (mul_le_of_le_one_left (hr.nonneg Y) ?_)
    have hn : 1 ≤ (Y.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨_,h⟩
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ hn
  simp only [if_neg h]
  exact (JetBd.zero _ _ _).mono (hr.nonneg Y)

include hy in
lemma weightedRoot_agrees (hw : Agrees A w k) :
    Agrees A (weightedRoot y w) (share A y k) := by
  intro X hX
  have hY : Level {y} := by simpa [Level] using hy
  obtain ⟨r,hr,hr'⟩ := ((window_eventually hX).and (window_eventually hY)).exists
  filter_upwards [hw X hX,eventually_ge_atTop (2*r+2)] with a h ha _ φ hp
  have he : residue a y ∈ project a X ↔ y ∈ X := by
    constructor
    · intro h
      obtain ⟨p,_,he,_⟩ := window_repr ha
      have hu := he {y} hr'
      simp only [project,image_singleton,Finset.singleton_inj] at hu
      have hs := mem_image_of_mem p h
      rw [he X hr,residue,hu] at hs
      exact hs
    exact fun h => residue_mem_project a h
  simp only [weightedRoot,he,project_size ha hr,h φ hp,evalData,share]

variable [NeZero P.L]
def torusDerivative (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (y : Blk) (x : A.Tangent)
    (w : Sequence) : Sequence :=
  fun a _ => pinnedDerivative A g m n y x a + weightedRoot y w a

lemma torusDerivative_carries (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (y : Blk)
    (x : A.Tangent) (w : Sequence) :
    Carries (torusDerivative A g m n y x w a) {y} := by
  intro z hz Y hn
  rw [mem_singleton.mp hz] at hn
  funext φ
  simp only [torusDerivative,pinnedDerivative,Pi.add_apply,Pi.sub_apply,pinned_at _ _ _ _ _ _ _ hn,
    weightedRoot,if_neg hn,Pi.zero_apply,sub_zero,add_zero]

def DerivativeLift (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (x : A.Tangent)
    (w : Sequence) : Prop :=
  Agrees A w (dotK A g m n x) ∧
    ∃ b, ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], NormBound A P.κ (w a) b

variable (F : Dynamics.Frame A g m C B) {x : A.Tangent} (hx : ‖x‖ ≤ 1/10)
  (room : Room A) (hw : DerivativeLift A g m n x w)

include F hy hw in
theorem torusDerivative_agrees :
    Agrees A (torusDerivative A g m n y x w) (blockData A g m n y x) := by
  intro X hX
  filter_upwards [pinned_derivative_agrees F.critical hy n x X hX,
    weightedRoot_agrees hy hw.1 X hX] with a h₁ h₂ _ φ hp
  rw [torusDerivative,Pi.add_apply,Pi.add_apply,h₁ φ hp,h₂ φ hp]
  rfl

include F hy hw room hx in
theorem torusDerivative_before :
    BeforeShift A {y} (torusDerivative A g m n y x w) (blockData A g m n y x) := by
  have hinput := rep_input hy (F.critical.blockMark F.small F.units hy n x).val
  have he : values (A.representative (F.critical.blockMark F.small F.units hy n x).val) =
      blockData A g m n y x := (rep_eq _).trans (F.critical.blockMark_eq F.small F.units hy n x).1
  have hmark := hinput.2.1
  rw [he] at hmark
  obtain ⟨b,hb⟩ := hw.2
  let e := unitPrice ((P.L:ℝ)^5) (1/54) 1
  refine ⟨hinput.1,readable_regular hmark.2.2,fun X hn _ => hmark.1 X (fun h => hn h.2) _,
    ⟨e+e+b,?_⟩,torusDerivative_agrees (F := F) hy hw⟩
  filter_upwards [hb,eventually_ge_atTop 29] with a h ha _
  have h₁ := pinned_norm (F.critical.dotCell_good F.small hx n hy) hy F.critical room ha n
  have h₂ := pinned_norm (good_empty A y) hy F.critical room ha n
  exact ⟨(h₁.minus h₂).plus (weightedRoot_bound h y),torusDerivative_carries A g m n y x w⟩

lemma torusDerivative_eval (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (y : Blk) (x : A.Tangent)
    (w : Sequence) (φ : Sm) :
    atField (torusDerivative A g m n y x w a) φ =
      BulkGas.mark Adj univ (fun _ => cellDirection A g m n y x φ)
        (atField (torusK A g m n a) φ) (atField (w a) φ) (residue a y) := by
  funext Y
  rw [atField,torusDerivative,Pi.add_apply,Pi.add_apply,pinned_derivative_at]
  rfl

def tangentGas (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (y : Blk) (x : A.Tangent)
    (w : Sequence) (t : ℂ) : Cylinder := fun a _ φ =>
  let i := residue a y
  Z (BulkGas.cellPath (siteWeight a A g m n φ) (fun _ => cellDirection A g m n y x φ) i t)
    (BulkGas.packPath (atField (torusK A g m n a) φ) (atField (w a) φ) i t)

lemma tangentGas_eq (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (y : Blk) (x : A.Tangent)
    (w : Sequence) (t : ℂ) (φ : Sm) :
    tangentGas A g m n y x w t a φ = density₀ a A g m n φ +
      t * density₁ a A g m n 0 (torusDerivative A g m n y x w a) φ := by
  have hz : FluctuationLaw.smearSource 0 = 0 := by ext; simp [FluctuationLaw.smearSource]
  rw [density₁,hz,Pi.zero_apply,Complex.ofReal_zero,Complex.exp_zero,one_mul,torusDerivative_eval]
  exact BulkGas.affine adj_refl (fun _ _ => adj_symm) (mem_univ _) _ _ _ _ _

end
end ConformalPhi4.Volume
