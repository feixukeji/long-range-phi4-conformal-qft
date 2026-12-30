import ConformalPhi4.WardWickStep
import ConformalPhi4.BMSOrbitStep

/-! The physical representatives of W₁, W₂, W₄ and their relabeling. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Wick
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {K₁ e : ℝ} {D : CovarianceData K₁ σ L e}
  {X : Finset Blk} {h t κ : ℝ}
variable {y : Blk} {i : ℕ} {z : E3} {j : Power} {g m : ℂ} {v : ℝ}

def anchor (y : Blk) : ({y} : Finset Blk) := ⟨y,mem_singleton_self _⟩

def atom (y : Blk) (z : E3) (j : Power) (g m : ℂ) (v : ℝ) : RemainderData σ hσ :=
  fun X φ => if hy : y ∈ X then
    if X = {y} then mark ⟨y,hy⟩ z j g m v φ else 0
  else 0

theorem at_anchor :
    atom (hσ := hσ) y z j g m v {y} = mark (anchor y) z j g m v := by
  funext φ; rw [atom,dif_pos (mem_singleton_self _),if_pos rfl]; rfl

theorem off (h : X ≠ {y}) : atom (hσ := hσ) y z j g m v X = fun _ => 0 := by
  funext φ
  unfold atom
  split_ifs <;> rfl

theorem single_cost {k : Option ℝ} {p : ℝ} {F : RemainderData σ hσ}
    (hf : ∀ X, IsPoly L i X → X ≠ {y} → F X = fun _ => 0) :
    globalCost L i p h k F ≤ polymerWeight L p {y} * localCost h k (F {y}) := by
  refine iSup_le fun x => ?_
  let I := {X : Finset Blk // IsPoly L i X ∧ x.val ∈ X}
  let f := fun X : I => polymerWeight L p X.val * localCost h k (F X.val)
  have hn (X : I) (he : X.val ≠ {y}) : f X = 0 := by
    cases k <;> simp [f,localCost,hf X.val X.property.1 he,zeroFieldNorm,fieldNorm]
  change ∑' X : I, f X ≤ _
  by_cases hb : IsPoly L i {y} ∧ x.val ∈ ({y} : Finset Blk)
  · let b : I := ⟨{y},hb⟩
    rw [tsum_eq_single b (fun X h => hn X fun he => h (Subtype.ext he))]
  · have he (X : I) := hn X fun h => hb (h ▸ X.property)
    simp [he]

lemma atom_cost (L i : ℕ) (h : ℝ) (k : Option ℝ) :
    globalCost L i 0 h k (atom (hσ := hσ) y z j g m v) ≤
      ENNReal.ofReal ((L:ℝ)^5) * localCost h k (mark (hσ := hσ) (anchor y) z j g m v) := by
  refine (single_cost (y := y) (F := atom (hσ := hσ) y z j g m v) (fun _ _ hx => off hx)).trans_eq ?_
  rw [at_anchor]
  simp [polymerWeight]

lemma single_poly (L : ℕ) (hy : y.lev = i) : IsPoly L i {y} :=
  ⟨Step.conn_singleton _ _,by simpa using hy⟩

theorem anchored (hy : y.lev = 0) (hz : z ∈ cube y.pos)
    (B : TraceBound σ hσ {y})
    (hf : fieldNorm h κ (mark (hσ := hσ) (anchor y) z j g m v) ≠ ⊤)
    (ht : zeroFieldNorm t (mark (hσ := hσ) (anchor y) z j g m v) ≠ ⊤) :
    Anchored L h t κ y (atom (hσ := hσ) y z j g m v) := by
  refine ⟨?_,?_,?_,ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)
    (atom_cost L 0 h (some κ)),ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht) (atom_cost L 0 t none)⟩
  · intro X hx
    rw [off (X := X) (y := y) (fun he => hx (he.symm ▸ single_poly L hy))]
    exact fun _ => rfl
  · intro X hx φ; rw [atom,dif_neg hx]
  · intro X
    by_cases he : X = {y}
    · subst X; rw [at_anchor]; exact mark_regular (anchor y) hz j B _ _ _
    rw [off he]; exact Regular.const _

theorem atom_layer (hy : y.lev = 1) (hz : z ∈ cube y.pos) :
    relabelRemainder L 0 1 (atom (hσ := hσ) y z j g m v) =
      atom (blockAtLayer 0 y) z j g m v := by
  funext X φ
  by_cases hb : X = {blockAtLayer 0 y}
  · subst X
    have hx := single_poly L (y := blockAtLayer 0 y) (i := 0) rfl
    let Y := ({blockAtLayer 0 y} : Finset Blk).image (blockAtLayer 1)
    have he : Y = {y} := by
      unfold Y; rw [image_singleton]; exact congrArg singleton (Blk.ext hy.symm rfl)
    let b : Y := ⟨y,by rw [he]; simp⟩
    have he' : (layerBlockEquiv hx.2 1).symm b = anchor (blockAtLayer 0 y) := by
      apply Subtype.ext
      exact mem_singleton.mp ((layerBlockEquiv hx.2 1).symm b).property
    have h₁ := layerFieldEquiv_trace hx.2 1 φ b (zeroIndex 2) hz
    rw [he'] at h₁
    rw [relabelRemainder,dif_pos hx,at_anchor,atom,dif_pos b.property,if_pos he,
      mark,mark,poly,poly,evaluate,evaluate,h₁,layer_potential]
  · rw [off hb,relabelRemainder]
    split_ifs with hx
    · have hne : X.image (blockAtLayer 1) ≠ {y} := by
        intro he
        apply hb
        rw [← image_blockAtLayer_image hx.2 1,he,image_singleton]
      rw [off hne]
    · rfl

end
end ConformalPhi4.BMS.Wick
