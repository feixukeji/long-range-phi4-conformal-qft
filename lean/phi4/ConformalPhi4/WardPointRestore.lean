import ConformalPhi4.WardPointVector
import ConformalPhi4.WardPointWick

/-! Physical collection of a linear point insertion. The error
comes from the changed weight and the clusters avoiding the point. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
open Volume Wick EndPoint
variable {X Y Z : Finset Blk} {K : Family A}
  (H : A.Critical g m) (hr : A.WickReady) (hu : UnitsSmall P ε)
  (hX : IsPoly P.L 0 X) (hx : y ∈ X) (h₈ : X.card ≤ 8)
variable (hm : ModeReady P ε) (hy : y.lev = 0) (odd : Bool)
  {v : A.V y} (hv : RealData v.val)
open BMS.Reality (RealData)
open Initial
variable (E : Operators A g m C B k y)
  (hL : (4096:ℝ)^9 ≤ P.L)
open BMS.Spatial
variable {z : E3} (hz : z ∈ cube y.pos)
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X

lemma box_cost {a b : ℝ} (ha : 0 ≤ a)
    (h : ENNReal.ofReal b ≤ polymerWeight P.L 0 X * ENNReal.ofReal a) :
    b ≤ boxPower P X * a := by
  rw [boxPower_eq,← ENNReal.ofReal_mul (boxPower_pos _ _).le] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (boxPower_pos _ _).le ha)).mp h

lemma cell_cost {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ENNReal.ofReal c ≤ ENNReal.ofReal b * unitCost P X a) :
    c ≤ boxPower P X * (b * (2^8 * (432*a))) := by
  rw [unitCost,mul_left_comm,← ENNReal.ofReal_mul hb] at h
  exact box_cost (by positivity) h

def pointField (P : Plan N) :=
  growth P.c P.G 1*2*(2^8 * (432*((P.CL+P.A)*P.A^(1/2:ℝ)))) + traceGapPrice P

def pointStar (P : Plan N) :=
  2*(2^8 * (432*((P.CL+P.A)*P.A^2))) + 8*2^8*changePrice P

lemma point_prices (P : Plan N) : 0 < pointField P ∧ 0 < pointStar P := by
  have h₁ := growth_pos P.cp P.G 1
  have h₂ := changePrice_pos P
  have h₃ := traceGapPrice_nn P
  have hp := P.Ap
  have hc := P.Cp
  unfold pointField pointStar
  constructor <;> positivity

include H hr hu hX hx h₈ hz in
theorem Critical.point_correction (k : ℕ) {u v : A.V y}
    (he : u.val = contact A g m k X (A.wickData g m k y z .linear))
    (hv : v.val = A.markedPure g m k y z X) :
    Anchored.size (u-v) ≤ boxPower P X * (growth P.c P.G 1*2*A.S.rg.h * (2^8*(432*unitField P ε))) ∧
    Anchored.starNorm (u-v) ≤ boxPower P X * (2*A.S.rg.t * (2^8*(432*unitStar P ε))) := by
  obtain ⟨K,hK⟩ := H.represents k
  let f := pointCell y z (A.physicalWeight g m k)
  obtain ⟨hreg,h₁,h₂⟩ := H.single_point hr (hX.2 y hx) hz k
  obtain ⟨hf,ht,_⟩ := H.collapse_estimate hr.2.2 hu hX h₈ hx hK f
    (fun _ h => pointCell_off _ h _) hreg
  have h : (u-v).val = BMS.Unit.correction P.L f (BMS.Unit.avoid P.L y K) X := by
    rw [Submodule.coe_sub,he,hv,point_collect hx A g m k (K := K) hK,
      BMS.Unit.mark,markedPure,add_sub_cancel_left]
  have hG := growth_pos P.cp P.G 1
  have hh := A.radius_pos
  have hs := zero_lt_one.trans_le A.ref_one
  have hp := P.Ap
  have hc := P.Cp
  have hε := A.S.small.range.1
  constructor
  · refine cell_cost (by unfold unitField; positivity) (by positivity) ?_
    rw [Anchored.size_eq,h]; exact hf.trans (mul_le_mul_of_nonneg_right h₁ zero_le)
  refine cell_cost (by unfold unitStar; positivity) (by positivity) ?_
  rw [Anchored.star_eq,h]; exact ht.trans (mul_le_mul_of_nonneg_right h₂ zero_le)

include H hr hu hm hX hx h₈ hz in
theorem Critical.point_restore (k : ℕ) :
    ∃ u v : A.V y, u.val = contact A g m (k+1) X (A.wickData g m (k+1) y z .linear) ∧
      v.val = A.markedPre g m k y z X ∧ RealData u.val ∧ Parity A (-1) u.val ∧
      Anchored.size (u-v) ≤ boxPower P X * (pointField P * Real.sqrt ε * A.S.rg.h) ∧
      Anchored.starNorm (u-v) ≤ boxPower P X * (pointStar P * ε^2 * A.S.rg.t) := by
  obtain ⟨w,v,hw,hv⟩ := H.both_points hr hX hx h₈ hz k
  have hy := hX.2 y hx
  obtain ⟨p,hp,_⟩ := H.wick_input hr.2.2 .linear hy hz (k+1)
  have hs := Frame.spare_single hy (v := p) (fun Y hn => by rw [hp,wickData,off hn])
  have hrp : RealData p.val := by rw [hp]; exact wick_real _ _ _ _ _ _ _
  have hpar : Parity A (-1) p.val := by
    rw [hp]
    intro Y φ
    rw [wickData,Wick.parity y hz,Power.sign,Complex.real_smul]; simp
  obtain ⟨u,he,_⟩ := collect_spare H hy hX hm hu (Or.inl rfl)
    ⟨p,hrp⟩ hs hs.even (mem_union_left _ hx) (k+1)
  have he' : u.val.val = contact A g m (k+1) X (A.wickData g m (k+1) y z .linear) := by
    rw [← hp]; exact he
  have hu' : Parity A (-1) u.val.val := by rw [he',← hp]; exact contact_parity H _ hpar
  obtain ⟨hf₀,ht₀⟩ := H.point_correction hr hu hX hx h₈ hz (k+1) he' hw
  obtain ⟨hf,ht⟩ := H.point_change hr hX hx h₈ hz k
  have hf' : Anchored.size (w-v) ≤ boxPower P X * (traceGapPrice P * Real.sqrt ε * A.S.rg.h) := by
    apply box_cost (mul_nonneg (mul_nonneg (traceGapPrice_nn _) (Real.sqrt_nonneg _)) A.radius_pos.le)
    rw [Anchored.size_eq,Submodule.coe_sub,hw,hv]; exact hf
  have ht' : Anchored.starNorm (w-v) ≤ boxPower P X * ((8*2^8*changePrice P)*ε^2*A.S.rg.t) := by
    have h₁ := changePrice_pos P
    have h₂ := zero_lt_one.trans_le A.ref_one
    apply box_cost (by positivity)
    rw [Anchored.star_eq,Submodule.coe_sub,hw,hv]; exact ht
  refine ⟨u.val,v,he',hv,u.property,hu',?_⟩
  rw [show u.val-v = (u.val-w)+(w-v) from (sub_add_sub_cancel _ _ _).symm]
  constructor
  · refine (map_add_le_add _ _ _).trans ((add_le_add hf₀ hf').trans_eq ?_)
    unfold pointField unitField
    rw [Real.sqrt_eq_rpow]; ring
  exact (map_add_le_add _ _ _).trans ((add_le_add ht₀ ht').trans_eq (by
    unfold pointStar unitStar; ring))

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
