import ConformalPhi4.WardChargeChange
import ConformalPhi4.WardFillParity

/-! Restoring a genuine contact output to the real space at either
anchor, including its parity and both norms. -/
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
variable {B₀ : Finset Blk} {odd : Bool}
open Volume.PairPlan (sign component)

lemma real_vector {w : Data A} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : AtMark A 0 B₀ w) (hx : x ∈ B₀) (hr : RealData w)
    (hf : large A 0 0 P.κ w ≤ ENNReal.ofReal a) (hm : mixed A 0 P.κ w ≤ ENNReal.ofReal b) :
    ∃ z : RealAt A x, z.val.val = w ∧ Anchored.size z.val ≤ a ∧ A.combined z.val ≤ b := by
  have h₁ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf
  have h₂ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_max_left _ _).trans hm)
  let z : A.V x := ⟨w,hw.1,fun X h => hw.2.1 X (fun h' => h (h' hx)),hw.2.2,h₁,h₂⟩
  refine ⟨⟨z,hr⟩,rfl,(ENNReal.ofReal_le_ofReal_iff ha).mp ?_,
    (ENNReal.ofReal_le_ofReal_iff hb).mp ?_⟩
  · rw [Anchored.size_eq]; exact hf
  · rw [combined_eq]; exact hm

lemma pure_of_even {v : A.V y} (hp : Anchored.even v = if odd then 0 else v) :
    Parity A (sign odd) v.val := by
  have he : component odd v = v := by rw [component,hp]; cases odd <;> simp
  rw [← he]
  cases odd
  · exact NoiseMap.parity_even v
  · exact NoiseMap.parity_odd v

variable (hm : ModeReady P ε) (hC : 0 < C) (hstep : D.MarkedBound P 10 ε C)
  (hu : UnitsSmall P ε) (E : Operators A g m C B k y)

include H in
lemma pure_free (v : A.V y) (hp : Parity A (sign odd) v.val) :
    Parity A (sign odd) (E.free v).val := by
  apply pure_of_even
  rw [← (E.parity H v).1,Frame.pure_even hp]
  split <;> simp

include H hm hC hstep hu in
theorem restored_vector (v : RealAt A y) (hp : Parity A (sign odd) v.val.val)
    (hb : IsPoly P.L 0 B₀) (hx : x ∈ B₀ ∪ {parentMark P.L y})
    (hd : d = 0 ∨ BlockGap B₀ {parentMark P.L y} d) :
    let W := fillPrice P B₀ * (2*C) * (2:ℝ)^(-d/2)
    ∃ z : RealAt A x, z.val.val = contact A g m (k+1) B₀ (E.free v.val).val ∧
      Parity A (sign odd) z.val.val ∧ Anchored.size z.val ≤ W * Anchored.size v.val ∧
      A.combined z.val ≤ W * A.combined v.val := by
  intro W
  have hW : 0 ≤ W := by have := fill_pos P B₀; unfold W; positivity
  obtain ⟨ht,hf,hg⟩ := restored H hb hu hm hC hstep E v.val hd
  have hr := contact_real (B₀ := B₀) H (k+1) (E.real H v.val v.property)
  rw [← ENNReal.ofReal_mul hW] at hf hg
  obtain ⟨z,hz,h₁,h₂⟩ := real_vector (mul_nonneg hW (apply_nonneg _ _))
    (mul_nonneg hW (combined_nn _)) ht hx hr hf hg
  exact ⟨z,hz,by rw [hz]; exact contact_parity H _ (pure_free H E _ hp),h₁,h₂⟩

end EndPoint
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
