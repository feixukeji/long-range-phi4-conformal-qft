import ConformalPhi4.WardPairLinear
import ConformalPhi4.WardPairEstimate
import ConformalPhi4.WardSourceUnit

/-! Two independent linearities of the concrete mixed corner. -/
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

open BMS.Projection
variable {x : Blk} {j : E3 → ℝ} {t d : ℝ}
  {U : PairPlan P} (R : U.Ready D ε) (H : A.Critical g m)
  (hx : x.lev = 0) (hy : y.lev = 0) (hj : Ward1.BC j) (ht : mass j ≤ t)
  (hd : d = 0 ∨ BlockGap (cover P.L {x}) (cover P.L {y}) d)

include R H hx hy hj in
theorem PairPlan.Ready.linear (n : ℕ) (v₁ v₂ : A.V x) (w : A.V y) (a b : ℝ) :
    let f := merge A g m n j
    f (a • v₁+b • v₂).val w.val = a • f v₁.val w.val + b • f v₂.val w.val ∧
    f w.val (a • v₁+b • v₂).val = a • f w.val v₁.val + b • f w.val v₂.val := by
  intro f
  obtain ⟨K,hK⟩ := H.represents n
  obtain ⟨⟨_,Q⟩,⟨_,_,_,Q'⟩,_⟩ := R.source.orbit A
  obtain ⟨hs,hf,_⟩ := bulk_finite H R.source.small (K := K) hK
  let r := Source.factor A.J.M.P (FluctuationLaw.smearSource j) 1
  let J := fun (v w : Family A) => crossing P.odd ε A.J.D.cov A.J.M.P (A.input g m n) K v w r
  have h {x y : Blk} (hx : x.lev = 0) (hy : y.lev = 0) (v : A.V x) (w : A.V y) :
      f v.val w.val = J (A.representative v) (A.representative w) := by
    have he := R.source.crossing_eq H (K := K) hK (source_input hx v)
      (mem_singleton_self _) (source_input hy w) hj
    rw [show values (A.representative v) = v.val from rep_eq v,
      show values (A.representative w) = w.val from rep_eq w] at he
    exact he
  let v := a • v₁ + b • v₂
  have hv (X) (φ) : A.representative v X φ = (a:ℂ)*A.representative v₁ X φ +
      (b:ℂ)*A.representative v₂ X φ := by
    rw [congrFun (rep_eq v) X,congrFun (rep_eq v₁) X,congrFun (rep_eq v₂) X]
    simp only [v,Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,
      Complex.real_smul]
  have hw := source_input hy w
  have h₁ := source_input hx v₁
  have h₂ := source_input hx v₂
  have hc := H.couplings R.source.small n
  have hr := factor_noise A.J.M hj le_rfl
  have hκ : 0 ≤ 2*P.κ := by linarith [P.κp]
  have hΔ : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  rw [h hx hy,h hx hy,h hx hy,h hy hx,h hy hx,h hy hx]
  constructor
  · funext X φ
    exact crossing_left (L := P.L) (e := ε) Q hκ A.alpha_nonneg A.radius_pos hc Q' hr A.S.pos
      hΔ hs hw.2.1.1 hf hw.2.2.1 (source_input hx v).2.1.1 (rep_anchor v)
      (source_input hx v).2.2.1 h₁.2.1.1 h₂.2.1.1 (rep_anchor v₁) (rep_anchor v₂)
      h₁.2.2.1 h₂.2.2.1 hv P.odd X φ
  · funext X φ
    exact crossing_right (L := P.L) (e := ε) Q hκ A.alpha_nonneg A.radius_pos hc Q' hr A.S.pos
      hs hw.2.1.1 hf hw.2.2.1 h₁.2.1.1 h₂.2.1.1 (rep_anchor v₁) (rep_anchor v₂)
      h₁.2.2.1 h₂.2.2.1 hv P.odd X φ

end
end ConformalPhi4.Volume
