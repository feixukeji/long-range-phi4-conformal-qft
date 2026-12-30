import ConformalPhi4.WardSourceSubtract
import ConformalPhi4.WardOneRegion
import ConformalPhi4.WardProbeReadings

/-! Norm control and realization of a translated difference on an
arbitrary region. No reality condition is needed for the error. -/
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
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {F} (G : Context F U) {j : E3 → ℝ} {X Y : Finset Blk}
  {w : Family A} {a d : ℝ}
  (hw : Volume.Input A (2*P.κ) X w) (hp : Located X j) (ht : mass j ≤ T)
  (hv : RealData (values w)) (ha : 0 ≤ a)
variable {u v z : Data A} (hX : IsPoly P.L 0 X)
  (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ))
  (hS : CleanRadius P U.src.CL U.src.cL U.src.er U.src.stepRatio ε)

structure Budget (A : D.Dynamics P ε) (X : Finset Blk) (u : Data A) (a : ℝ) : Prop where
  region : IsPoly P.L 0 X
  mark : AtMark A 0 X u
  nn : 0 ≤ a
  mixed_le : mixed A 0 P.κ u ≤ ENNReal.ofReal a

namespace Budget
variable (h : Budget A X u a)
include h

lemma finite :
    Volume.large A 0 0 P.κ u ≠ ⊤ ∧ Volume.star A 0 0 u ≠ ⊤ := by
  refine ⟨?_,ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_max_left _ _).trans h.mixed_le)⟩
  intro he
  have hi : ENNReal.ofReal (ε^2) * Volume.large A 0 0 P.κ u ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_max_right _ _).trans h.mixed_le)
  have hp := A.S.small.range.1
  exact hi (by rw [he,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'])

lemma vector (hy : y ∈ X) : ∃ w : A.V y, w.val = u ∧ A.combined w ≤ a := by
  let w : A.V y := ⟨u,h.mark.1,fun Y hn => h.mark.2.1 Y (fun e => hn (e hy)),h.mark.2.2,
    h.finite.1,h.finite.2⟩
  refine ⟨w,rfl,(ENNReal.ofReal_le_ofReal_iff h.nn).mp ?_⟩
  rw [combined_eq]
  exact h.mixed_le

lemma sub (hv : Budget A X v d) : Budget A X (u-v) (a+d) := by
  obtain ⟨y,hy⟩ := h.region.1.1
  obtain ⟨p,hp,ha⟩ := h.vector hy
  obtain ⟨q,hq,hd⟩ := hv.vector hy
  have he : (p-q).val = u-v := by rw [Submodule.coe_sub,hp,hq]
  have hs := Anchored.spec (p-q)
  have hc := ENNReal.ofReal_le_ofReal ((combined_sub p q).trans (add_le_add ha hd))
  rw [combined_eq,he] at hc
  refine ⟨h.region,⟨he ▸ hs.support,?_,he ▸ hs.regular⟩,add_nonneg h.nn hv.nn,hc⟩
  intro Y hn φ
  rw [Pi.sub_apply,Pi.sub_apply,h.mark.2.1 Y hn,hv.mark.2.1 Y hn,sub_zero]

lemma mono (hd : a ≤ d) : Budget A X u d :=
  ⟨h.region,h.mark,h.nn.trans hd,h.mixed_le.trans (ENNReal.ofReal_le_ofReal hd)⟩

include G hf hr in
theorem translated (n : ℕ) :
    ∃ w : Family A, values w = translate A (offset A n f) u ∧ Volume.Input A (2*P.κ) X w ∧
      U.charge A w ≤ ENNReal.ofReal (translatedPrice D U M r * a) := by
  have hε := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₀ := F.small.2.trans (pow_le_one₀ A.S.small.range.1.le hε)
  have hl := move_large 0 h.mark (fun _ hx => TestAt.regulator A n hf hr hx)
  obtain ⟨w,he,hw⟩ := realize h₀ h.region (shift_support h.mark _)
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.finite.1) hl)
  refine ⟨w,he,hw,?_⟩
  rw [ENNReal.ofReal_mul (translated_pos U D hf.2.1 r).le]
  exact (translated_charge hf hr h.mark h.finite.1 h.finite.2 U n he).trans
    (mul_le_mul_of_nonneg_left h.mixed_le zero_le)

end Budget

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
