import ConformalPhi4.WardSourceMap
import ConformalPhi4.WardConstantReal

/-! Reality of the normalized source step from the concrete four corners. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 1400000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {n : ℕ} {k K : Family A} {y : Blk} {B : Finset Blk}
open Dynamics Joint
attribute [local irreducible] Dg
variable {S : SourcePlan P} (R : S.Ready D ε) (H : A.Critical g m)
  (T : StepLine A.J.M P.odd (A.input g m n) K k y)
  (hK : values K = A.bulkInput g m n)
  (hk : Input A (2*P.κ) B k) (hy : y ∈ B)
open BMS.Projection
variable (hy₀ : y.lev = 0) {r : Sm → ℝ} {b : ℝ} (hr : Noise A.J.M.P r b)
local notation "par" => parentMark P.L y
open FSp BMS.Reality Source FluctuationLaw
open scoped ComplexConjugate
variable {j : E3 → ℝ}
  (hnoise : Noise A.J.M.P (err A.J.M.P (smearSource j) 1) b)
  (E : NoiseMap A g m n y (err A.J.M.P (smearSource j) 1))
  (U : NoiseMap A g m n y (evenErr A.J.M.P (smearSource j)))

include H in
theorem corner_real {v w : Data A} (hv : RealData v) (hw : RealData w)
    {a c : ℂ} (ha : conj a = a) (hc : conj c = c) (n : ℕ) (j : E3 → ℝ) :
    RealData (corner A g m n j v w a c) := by
  intro Z φ
  have hi := input_real A g m n
  have hs := (H.adm n).support
  have hb : RealData (A.bulkInput g m n) := stepInput_real hi hs _
  have hg := Complex.conj_eq_iff_im.mpr hi.1
  have hm := Complex.conj_eq_iff_im.mpr hi.2.1
  have hf := frozen hi hs ε A.J.D.cov A.J.M.P
  unfold corner
  dsimp only
  split
  swap
  · exact map_zero _
  apply real_finite
  · intro x
    split <;> simp only [← Complex.exp_conj,map_neg,potential_real hg hm,map_one]
  · intro X ζ
    split
    · simp only [map_add,map_mul,ha,hc,weight,Complex.conj_ofReal]
      rw [hb,hv,hw]
    · exact map_zero _
  · intro x ζ
    split <;> simp only [localP,map_sub,← Complex.exp_conj,map_neg,potential_real hg hm,map_zero]
  · intro W l
    split
    · rw [map_add,(hf W l).1,(hf W l).2]
    · exact map_zero _
  · intro l
    rw [map_sum]
    exact sum_congr rfl fun W _ => (hf W l).1

include H in
theorem oneMark_real {v : Data A} (hv : RealData v) (n : ℕ) (j : E3 → ℝ) :
    RealData (oneMark A g m n j v) := by
  have h₀ : RealData (0 : Data A) := fun _ _ => map_zero _
  intro X φ
  rw [oneMark,Pi.sub_apply,Pi.sub_apply,map_sub,
    corner_real H hv h₀ (map_one _) (map_zero _) n j,
    corner_real H hv h₀ (map_zero _) (map_zero _) n j]

namespace NoiseMap

include R H hy₀ hnoise in
theorem difference (v : A.V y) :
    (E.map v).val = toFineLayer P.L
      (oneMark A g m n j v.val - oneMark A g m n 0 v.val) := by
  have hd := R.difference H (E.line v) E.background (source_input hy₀ v)
    (mem_singleton_self _) hnoise
  have hv : values (A.representative v) = v.val := rep_eq v
  rw [hv] at hd
  rw [E.formula,hd]

include R H hy₀ hnoise in
theorem real (v : A.V y) (hv : RealData v.val) : RealData (E.map v).val := by
  rw [E.difference R H hy₀ hnoise,rename_apply]
  apply RealData.relabel
  intro X φ
  rw [Pi.sub_apply,Pi.sub_apply,map_sub,oneMark_real H hv,oneMark_real H hv]

end NoiseMap
end
end ConformalPhi4.Volume
