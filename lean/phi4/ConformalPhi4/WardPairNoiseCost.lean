import ConformalPhi4.WardPairParity
import ConformalPhi4.WardPairOperator

/-! Distance estimates for two insertions carrying an arbitrary real
noise weight. The mass of the weight is paid just once. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 2300000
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

def response (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (K : Family A) (r : Sm → ℝ)
    (u : A.V x) (v : A.V y) : Data A :=
  crossing P.odd ε A.J.D.cov A.J.M.P (A.input g m n) K
    (A.representative u) (A.representative v) r

def noisePrice (U : PairPlan P) := 8/U.β * Joint.Pair.responsePrice P.L P.K₀ U.CL U.es U.er

lemma noise_pos (U : PairPlan P) : 0 < U.noisePrice :=
  mul_pos (div_pos (by norm_num) U.bp) (Joint.Pair.responsePrice_pos P.odd P.kp U.cp U.sp U.rp)

include R H hx hy hK hr in
theorem Ready.noise_raw (u : A.V x) (v : A.V y) :
    let W := response A g m n K r u v
    AtMark A 1 (cover P.L {x} ∪ cover P.L {y}) W ∧
    large A 1 11 P.κ W ≤ ENNReal.ofReal (U.noisePrice * b * Anchored.size u * Anchored.size v) := by
  intro W
  obtain ⟨⟨_,Q⟩,⟨_,_,_,Q'⟩,_⟩ := R.source.orbit A
  obtain ⟨h₀,hS⟩ := R.extract A
  obtain ⟨hs,hf,hz⟩ := bulk_finite H R.source.small hK
  obtain ⟨h₁,_⟩ := R.gates H hK
  have hu := source_input hx u
  have hv := source_input hy v
  have hΔ : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  have h := Joint.Pair.crossing_bound (L := P.L) (e := ε) Q (by linarith [P.κp]) A.alpha_nonneg
    A.radius_pos (H.couplings R.source.small n) Q' hr A.S.pos hΔ A.double_scale hs hu.2.1.1
    (rep_anchor u) hf hu.2.2.1 hz hu.2.2.2 U.src.large U.bp U.root h₀ hS P.κp.le
    (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num) (H.adm n) P.kp U.cp U.sp U.rp U.budget
    hv.2.1.1 (rep_anchor v) hv.2.2.1 hv.2.2.2
  refine ⟨⟨h.1,?_,h.2.2.2.1⟩,(h.2.2.2.2.1 h₁).trans ?_⟩
  · intro X hn φ
    simp only [cover,image_singleton,union_subset_iff,singleton_subset_iff] at hn
    by_cases he : up (L := P.L) x ∈ X
    · exact h.2.2.1 X (fun h => hn ⟨he,h⟩) φ
    exact h.2.1 X he φ
  have hp := U.noise_pos
  have hb := hr.nn
  have hm := apply_nonneg Anchored.size u
  have hw (z : Blk) (a : A.V z) :
      large A 0 0 (2*P.κ) (values (A.representative a)) ≤ ENNReal.ofReal (Anchored.size a) :=
    (large_double (A := A) (a := P.κ) (Or.inl rfl)).trans_eq (rep_norm (A := A) (a := P.κ) a)
  conv_rhs =>
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hp.le hb) hm),ENNReal.ofReal_mul (mul_nonneg hp.le hb),
      noisePrice,mul_assoc (8 / U.β),ENNReal.ofReal_mul (div_nonneg (by norm_num) U.bp.le),mul_assoc
        (ENNReal.ofReal (8/U.β)) _ (ENNReal.ofReal (Anchored.size u))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hw _ u) zero_le) zero_le) (hw _ v) zero_le zero_le

include R H hx hy hK hd hr in
theorem Ready.noise_bound (u : A.V x) (v : A.V y) :
    let W := response A g m n K r u v
    large A 1 0 P.κ W ≤
      ENNReal.ofReal (U.noisePrice * b * (2:ℝ)^(-d/2) * Anchored.size u * Anchored.size v) := by
  intro W
  obtain ⟨hs,hb⟩ := R.noise_raw H hx hy hK hr u v
  have hh : (cover P.L {x}).Nonempty := (singleton_nonempty _).image _
  have hl : (cover P.L {y}).Nonempty := (singleton_nonempty _).image _
  refine (distance hh hl hs hd (by norm_num : (0:ℝ) ≤ 10) (fun X => fieldNorm A.S.rg.h P.κ (W X))
    (fun X he => by change W X = _ at he; simp [he,fieldNorm])).trans
      ((mul_le_mul_of_nonneg_left hb zero_le).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

end PairPlan
end
end ConformalPhi4.Volume
