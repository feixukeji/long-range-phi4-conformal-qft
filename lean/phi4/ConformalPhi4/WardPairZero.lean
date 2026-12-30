import ConformalPhi4.WardPairNoiseDiff
import ConformalPhi4.WardSourceDiagonal

/-! Parity of the zero-source merge and its relabeled components. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 2800000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {n : ℕ} {k K : Family A} {y : Blk} {B : Finset Blk}
open Dynamics Joint
attribute [local irreducible] Dg

namespace PairPlan
open Source FluctuationLaw
variable {U : PairPlan P} (R : U.Ready D ε) (H : A.Critical g m)
  {x : Blk} (hx : x.lev = 0) (hy : y.lev = 0)
  (hK : values K = A.bulkInput g m n)
  {j : E3 → ℝ} (hj : Ward1.BC j) {t d : ℝ} (ht : mass j ≤ t)
  (hd : d = 0 ∨ BlockGap (cover P.L {x}) (cover P.L {y}) d)
  {r : Sm → ℝ} {b : ℝ} (hr : Noise A.J.M.P r b)
open Anchored
open BMS.Projection (toFineLayer rename_apply)

include R H hx hy in
theorem Ready.free_flip {s q : ℂ} (u : A.V x) (v : A.V y)
    (hs : Parity A s u.val) (hq : Parity A q v.val) (n : ℕ) :
    Parity A (s*q) (merge A g m n 0 u.val v.val) := by
  obtain ⟨K,hK⟩ := H.represents n
  have he : values (A := A) K = A.bulkInput g m n := hK
  have hj : Ward1.BC (0:E3 → ℝ) :=
    ⟨measurable_const,⟨0,fun _ => by simp⟩,⟨0,fun _ _ => rfl⟩⟩
  have hz : factor A.J.M.P (smearSource 0) 1 = fun _ => 1 := by
    have h : smearSource (0:E3 → ℝ) = 0 := by funext ζ; simp [smearSource]
    funext ζ; simp [h,factor,ProbabilityTheory.variance_zero]
  rw [R.factor_eq H hx hy he hj,hz]
  obtain ⟨⟨_,Q⟩,⟨_,_,_,Q'⟩,_⟩ := R.source.orbit A
  obtain ⟨h₀,hf,_⟩ := bulk_finite H R.source.small he
  have hu := source_input hx u
  have hv := source_input hy v
  have hsym : ∀ X φ, K X (-φ) = K X φ := by
    intro X φ
    change values (A := A) K X (-φ) = values (A := A) K X φ
    rw [he]
    exact stepInputK_neg (H.adm n).support (H.adm n).symmetry _ X φ
  have hs' : ∀ X φ, A.representative u X (-φ) = s*A.representative u X φ := by
    intro X φ; rw [congrFun (rep_eq u) X,hs]
  have hq' : ∀ X φ, A.representative v X (-φ) = q*A.representative v X φ := by
    intro X φ; rw [congrFun (rep_eq v) X,hq]
  intro X φ
  exact crossing_flip (L := P.L) (e := ε) Q (by linarith [P.κp]) A.alpha_nonneg A.radius_pos
    (H.couplings R.source.small n) Q' (no_noise A.J.M) A.S.pos h₀ hu.2.1.1 (rep_anchor u)
    hf hu.2.2.1 hv.2.1.1 (rep_anchor v) hv.2.2.1 hsym hs' hq' P.odd X φ

def sign (odd : Bool) : ℂ := if odd then -1 else 1

def component (odd : Bool) (u : A.V x) : A.V x := if odd then u - even u else even u

lemma component_val (odd : Bool) (u : A.V x) :
    (component odd u).val = part A (sign odd) u.val := by
  cases odd
  · exact funext fun X => funext fun φ => by
      simp only [part,component,sign,if_false,Bool.false_eq_true,one_mul,NoiseMap.even_value]
  · funext X φ
    simp only [part,component,sign,if_true,Submodule.coe_sub,Pi.sub_apply,NoiseMap.even_value]
    ring

lemma component_size (odd : Bool) (u : A.V x) : Anchored.size (component odd u) ≤ Anchored.size u := by
  have h₁ := flip_size_le u
  have h₂ := map_add_le_add Anchored.size u (flip u)
  cases odd
  · change Anchored.size (even u) ≤ _
    rw [even_apply,map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith
  · have he : component true u = (1/2:ℝ) • (u + -flip u) := by
      apply Subtype.ext
      funext X φ
      simp only [component,if_true,Submodule.coe_sub,Pi.sub_apply,NoiseMap.even_value,
        Submodule.coe_smul_of_tower,Submodule.coe_add,Submodule.coe_neg,Pi.add_apply,Pi.smul_apply,
        Pi.neg_apply,Complex.real_smul,flip_val]
      push_cast; ring
    rw [he,map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    have h₃ := map_add_le_add Anchored.size u (-flip u)
    rw [map_neg_eq_map] at h₃
    linarith

lemma component_transfer (odd : Bool) (u : A.V x) {W : Data A} (he : u.val = toFineLayer P.L W) :
    (component odd u).val = toFineLayer P.L (part A (sign odd) W) := by
  have hf : flipData u.val = toFineLayer P.L (flipData W) := by
    rw [he]
    exact flip_relabel (i := 1) (fun _ _ _ => rfl) P.odd.pos
  rw [component_val]
  funext X φ
  change (u.val X φ + sign odd * flipData u.val X φ)/2 = _
  rw [hf,he,rename_apply,rename_apply,rename_apply]
  simp only [relabelRemainder]
  split_ifs
  · rfl
  · simp

end PairPlan
end
end ConformalPhi4.Volume
