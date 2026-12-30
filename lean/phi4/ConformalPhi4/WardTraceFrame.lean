import ConformalPhi4.WardTraceTaylor
import ConformalPhi4.WardPoint

/-! Point and affine coordinates on a small fine support, independent
of the two derivative radii. -/
open MeasureTheory Filter Topology Metric
open scoped ContDiff Convolution InnerProductSpace ENNReal
namespace ConformalPhi4.BMS.Spatial
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 1400000

variable {σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} (φ : Field σ hσ X) (x : X)
open Finset
variable {z u : E3}

def atPoint (a : Low) (z : E3) (hz : z ∈ cube x.val.pos) :
    Field σ hσ X →ₗ[ℝ] ℝ where
  toFun f := fieldTrace f x a z
  map_add' f g := trace_sum f g _ _ hz
  map_smul' c f := trace_scale c f _ _ hz

def one (σ : ℕ) (hσ : 2 ≤ σ) (X : Finset Blk) : Field σ hσ X :=
  restrictSmooth σ hσ X (cst 1)
def axis (σ : ℕ) (hσ : 2 ≤ σ) (X : Finset Blk) (z : E3) (j : Fin 3) : Field σ hσ X :=
  restrictSmooth σ hσ X (crdF j (z j))

lemma one_bound : directionNorm σ hσ X (one σ hσ X) ≤ 1 := by
  apply directionNorm_restrict_le _ zero_le_one
  intro l _
  refine C2_le _ zero_le_one fun a ha y _ => ?_
  obtain ⟨c,hc,he⟩ := pa_cst a 1
  rw [he,cst_apply]; simpa using hc

lemma axis_bound (ho : Odd L) (hx : IsPoly L 0 X) (h8 : X.card ≤ 8)
    (hz : z ∈ cube x.val.pos) (j : Fin 3) :
    directionNorm σ hσ X (axis σ hσ X z j) ≤ 15 := by
  apply directionNorm_restrict_le _ (by norm_num)
  intro l hl
  refine C2_le _ (by norm_num) fun a ha y hy => ?_
  rcases pa_cases ha (crdF j (z j)) with h|⟨i,h⟩|⟨i,k,h⟩ <;> rw [h]
  · exact (norm_le_pi_norm (y-z) j).trans (point_distance ho hx h8 x.property hl hz hy)
  · rw [pd_crd,cst_apply]; split <;> norm_num
  · rw [pd_crd,pd_cst]; change |(0:ℝ)| ≤ _; norm_num

lemma trace_sub (f g : Field σ hσ X) (a : Low) (hu : u ∈ cube x.val.pos) :
    fieldTrace (f-g) x a u = fieldTrace f x a u - fieldTrace g x a u :=
  map_sub (atPoint x a u hu) _ _

lemma order_one (i : Fin 3) : order (first i).val = 1 := (test_first i 0).2
lemma order_two (i j : Fin 3) : order (second i j).val = 2 := (test_second i j 0).2

lemma pa_second (i j : Fin 3) (f : Sm) :
    pa (second i j).val f = pd i (pd j f) := by
  fin_cases i <;> fin_cases j <;> simp [second,pa,pow_two,Module.End.mul_apply,pd_comm]
  all_goals exact pd_comm _ _ _

lemma low_cases (a : Low) : a = zeroIndex 2 ∨ (∃ i, a = first i) ∨ ∃ i j, a = second i j := by
  have ha := mem_mi.mp a.property
  have h :
      (a.val 0 = 0 ∧ a.val 1 = 0 ∧ a.val 2 = 0) ∨
      (a.val 0 = 1 ∧ a.val 1 = 0 ∧ a.val 2 = 0) ∨
      (a.val 0 = 0 ∧ a.val 1 = 1 ∧ a.val 2 = 0) ∨
      (a.val 0 = 0 ∧ a.val 1 = 0 ∧ a.val 2 = 1) ∨
      (a.val 0 = 2 ∧ a.val 1 = 0 ∧ a.val 2 = 0) ∨
      (a.val 0 = 0 ∧ a.val 1 = 2 ∧ a.val 2 = 0) ∨
      (a.val 0 = 0 ∧ a.val 1 = 0 ∧ a.val 2 = 2) ∨
      (a.val 0 = 1 ∧ a.val 1 = 1 ∧ a.val 2 = 0) ∨
      (a.val 0 = 1 ∧ a.val 1 = 0 ∧ a.val 2 = 1) ∨
      (a.val 0 = 0 ∧ a.val 1 = 1 ∧ a.val 2 = 1) := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h
  · exact .inl (Subtype.ext (by funext i; fin_cases i <;> simp [zeroIndex,h.1,h.2.1,h.2.2]))
  · exact .inr (.inl ⟨0,Subtype.ext (by funext i; fin_cases i <;> simp [first,h.1,h.2.1,h.2.2])⟩)
  · exact .inr (.inl ⟨1,Subtype.ext (by funext i; fin_cases i <;> simp [first,h.1,h.2.1,h.2.2])⟩)
  · exact .inr (.inl ⟨2,Subtype.ext (by funext i; fin_cases i <;> simp [first,h.1,h.2.1,h.2.2])⟩)
  · exact .inr (.inr ⟨0,0,Subtype.ext (by funext i; fin_cases i <;> simp [second,h.1,h.2.1,h.2.2])⟩)
  · exact .inr (.inr ⟨1,1,Subtype.ext (by funext i; fin_cases i <;> simp [second,h.1,h.2.1,h.2.2])⟩)
  · exact .inr (.inr ⟨2,2,Subtype.ext (by funext i; fin_cases i <;> simp [second,h.1,h.2.1,h.2.2])⟩)
  · exact .inr (.inr ⟨0,1,Subtype.ext (by funext i; fin_cases i <;> simp [second,h.1,h.2.1,h.2.2])⟩)
  · exact .inr (.inr ⟨0,2,Subtype.ext (by funext i; fin_cases i <;> simp [second,h.1,h.2.1,h.2.2])⟩)
  · exact .inr (.inr ⟨1,2,Subtype.ext (by funext i; fin_cases i <;> simp [second,h.1,h.2.1,h.2.2])⟩)

variable (hz : z ∈ cube x.val.pos)
local notation "e" => (atPoint (hσ := hσ) x (zeroIndex 2) z hz)
local notation "d" j => (atPoint (hσ := hσ) x (first j) z hz)

lemma dual_one : e (one σ hσ X) = 1 := by
  change fieldTrace (restrictSmooth _ _ _ _) _ _ _ = _
  rw [trace_restrictSmooth _ _ _ hz,show (zeroIndex 2).val = 0 by rfl,pa_zero,cst_apply]

lemma dual_axis (j : Fin 3) : e (axis σ hσ X z j) = 0 := by
  unfold atPoint axis
  change fieldTrace _ _ _ _ = _
  rw [trace_restrictSmooth _ _ _ hz,show (zeroIndex 2).val = 0 by rfl,pa_zero,crdF_apply,sub_self]

lemma grad_one (j : Fin 3) : (d j) (one σ hσ X) = 0 := by
  simp only [atPoint,one,axis,LinearMap.coe_mk,AddHom.coe_mk]
  rw [trace_restrictSmooth _ _ _ hz,first,pa_single,pd_cst]
  rfl

lemma grad_axis (j k : Fin 3) : (d j) (axis σ hσ X z k) = if j = k then 1 else 0 := by
  simp only [atPoint,one,axis,LinearMap.coe_mk,AddHom.coe_mk]
  rw [trace_restrictSmooth _ _ _ hz,first,pa_single,pd_crd,cst_apply]

end
end ConformalPhi4.BMS.Spatial
