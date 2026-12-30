import ConformalPhi4.WardSpare
import ConformalPhi4.WardFillVector

/-! Charge both projections after collecting a second unit. The
center of the output may be either anchor. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace EndPoint
open Volume Polymer Cluster Ins
variable {X Y Z : Finset Blk} {x : Blk} {d : ℝ}

variable (H : A.Critical g m) {Λ : Finset Blk} {r : ℕ}
variable (hε : Small P ε) (hl : Limits A g m)
variable (hx : x.lev = 0) (hy : y.lev = 0)
variable {B₀ : Finset Blk}
open Extraction
variable {B₀ : Finset Blk} (hb : IsPoly P.L 0 B₀)
  (hm : ModeReady P ε) (hu : UnitsSmall P ε) {a b : ℝ}
  (hd : d = 0 ∨ BlockGap B₀ {y} d)

include H in
lemma contact_even {v : A.V y} {u : A.V x}
    (he : u.val = contact A g m k B₀ v.val) :
    (Anchored.even u).val = contact A g m k B₀ (Anchored.even v).val := by
  have hf : (Anchored.flip u).val = contact A g m k B₀ (Anchored.flip v).val := by
    change Anchored.flipData u.val = contact A g m k B₀ (Anchored.flipData v.val)
    rw [he,contact_flip H]
  let T := collectMap A g m k B₀
  rw [Anchored.even_apply,Anchored.even_apply]
  simp only [Submodule.coe_smul_of_tower,Submodule.coe_add,he,hf]
  change (1/2:ℝ) • (T v.val + T (Anchored.flip v).val) =
    T ((1/2:ℝ) • (v.val + (Anchored.flip v).val))
  rw [map_smul,map_add]

include H hb hy hm hu hd in
lemma contact_spare {v : A.V y} (hv : Spare v a) (k : ℕ) :
    Volume.large A 0 0 P.κ (contact A g m k B₀ v.val) ≤
      ENNReal.ofReal (fillPrice P B₀ * (2:ℝ)^(-d/2) * a) := by
  have h := (contact_cost H hb hy hm.1.1 hu k v (by norm_num : (-1:ℝ) ≤ 0) le_rfl hd).1
  rw [zero_add] at h
  have hp := fill_pos P B₀
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ fillPrice P B₀ * (2:ℝ)^(-d/2))]
  exact h.trans (mul_le_mul_of_nonneg_left hv.2 zero_le)

include H hb hy hm hu hd in
theorem collect_spare (v : RealAt A y) (hv : Spare v.val a)
    (he : Spare (A := A) (Anchored.even v.val) b) (hx : x ∈ B₀ ∪ {y}) (k : ℕ) :
    let W := fillPrice P B₀ * (2:ℝ)^(-d/2)
    ∃ u : RealAt A x, u.val.val = contact A g m k B₀ v.val.val ∧
      Anchored.size u.val ≤ W * a ∧ Anchored.size (Anchored.even u.val) ≤ W * b := by
  intro W
  have hW : 0 ≤ W := mul_nonneg (fill_pos _ _).le (by positivity)
  have h₁ := contact_spare H hy hb hm hu hd hv k
  have h₂ := (PairPlan.mixed_le (A := A) hm _).trans h₁
  have hs := contact_support H hb hm.1.1 k v.val
  have hr : RealData (contact A g m k B₀ v.val.val) := contact_real H k v.property
  obtain ⟨u,hu',h₃,_⟩ := real_vector (mul_nonneg hW hv.1) (mul_nonneg hW hv.1)
    hs hx hr h₁ h₂
  refine ⟨u,hu',h₃,(ENNReal.ofReal_le_ofReal_iff (mul_nonneg hW he.1)).mp ?_⟩
  rw [Anchored.size_eq,contact_even H hu']
  exact contact_spare H hy hb hm hu hd he k

end EndPoint
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
