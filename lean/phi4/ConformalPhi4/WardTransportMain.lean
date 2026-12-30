import ConformalPhi4.WardConstantFamily
import ConformalPhi4.WardSourceDiagonal

/-! Main and free operators on the real-valued space used for sources. -/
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

theorem Operators.main_real (E : Operators A g m C B k y) (v : A.V y)
    (hv : RealData v.val) : RealData (E.main v).val := by
  obtain ⟨o,_,he⟩ := E.realize v
  erw [he,o.main_eq,formula_relabel (v := v) o.line]
  apply RealData.relabel
  intro Z φ
  have hi := A.input_real g m k
  have hg := Complex.conj_eq_iff_im.mpr hi.1
  have hm := Complex.conj_eq_iff_im.mpr hi.2.1
  have hw : RealData (fun X => rep (A := A) (a := P.κ) v X) := by rw [rep_val]; exact hv
  rw [mainFormula,principalMap,map_sum]
  refine sum_congr rfl fun X _ => ?_
  unfold principalTerm
  split
  swap
  · exact map_zero _
  rw [map_mul,meanMark,← integral_conj,uncovered,← Complex.exp_conj,map_neg,
    potential_real (by rw [map_mul,Complex.conj_ofReal,hg]) (by rw [map_mul,Complex.conj_ofReal,hm])]
  exact congrArg (· * _) (integral_congr_ae (ae_of_all _ fun _ => hw _ _))

theorem Operators.free_formula (E : Operators A g m C B k y) (H : A.Critical g m) (v : A.V y) :
    (E.free v).val = toFineLayer P.L (Volume.oneMark A g m k 0 v.val) := by
  obtain ⟨o,hf,_⟩ := E.realize v
  have he := Volume.oneMark_zero H o.line o.bulk (rep_support v)
  have hv : Volume.values (A.representative v) = v.val := rep_eq v
  rw [hv] at he
  rw [hf,o.free_eq,he]
  rfl

def reflected (A : D.Dynamics P ε) : Submodule ℝ A.RealV :=
  (Mirror.reflection A.S.rg.σ A.S.rg.hσ P.L A.S.rg.h A.S.rg.t P.κ Δ₀).comap
    (A.realSpace Δ₀).subtype

namespace Frame
variable (F : Frame A g m C B)

def mainR (k : ℕ) : Module.End ℝ A.RealV :=
  ((centerMain (F.step k)).comp (A.realSpace Δ₀).subtype).codRestrict _ fun v => by
    change RealData (centerMain (F.step k) v.val).val
    rw [centerMain,LinearMap.comp_apply,move_val]
    exact (F.step k).main_real _ v.property

theorem free_formula (k : ℕ) (v : A.RealV) :
    (F.freeR k v).val.val = toFineLayer P.L (Volume.oneMark A g m k 0 v.val.val) := by
  change ((F.step k).central v.val).val = _
  rw [Operators.central,LinearMap.comp_apply,move_val,(F.step k).free_formula F.critical]

theorem reflect (k : ℕ) (v : A.RealV) (hv : v ∈ reflected A) :
    F.freeR k v ∈ reflected A := by
  change ∀ i, Mirror.Symmetric i ((F.step k).central v.val).val
  rw [Operators.central,LinearMap.comp_apply,move_val]
  exact ((F.step k).reflect F.critical v.val hv).1

theorem free_parity (k : ℕ) (v : A.RealV) :
    F.freeR k (A.realEven v) = A.realEven (F.freeR k v) :=
  Subtype.ext (central_even F.critical (F.step k) v.val)

theorem main_estimates (k : ℕ) (v : A.RealV) :
    Anchored.size (F.mainR k v).val ≤ 4096^8 * Anchored.size v.val ∧
    Anchored.starNorm (F.mainR k v).val ≤ 4096^8 * P.K₀ * A.mixInput v.val := by
  obtain ⟨U⟩ := F.critical.principal_operator F.ready.2.2 A.local_est le_rfl
    (by linarith [P.κp]) F.large P.kp k Δ₀
  change Anchored.size (A.move (parent_origin P) ((F.step k).main v.val)) ≤ _ ∧
    Anchored.starNorm (A.move (parent_origin P) ((F.step k).main v.val)) ≤ _
  rw [(move_size _ _).1,(move_size _ _).2.1,(F.step k).main_eq U]
  exact ⟨U.main_h _,U.main_star _⟩

theorem error_estimates (k : ℕ) (v : A.RealV) :
    Anchored.size (F.freeR k v - F.mainR k v).val ≤ B * ε^(1/4:ℝ) * Anchored.size v.val ∧
    Anchored.starNorm (F.freeR k v - F.mainR k v).val ≤ B * ε * A.mixInput v.val := by
  have he : (F.freeR k v - F.mainR k v).val =
      A.move (parent_origin P) ((F.step k).free v.val - (F.step k).main v.val) := by rw [map_sub]; rfl
  rw [he,(move_size _ _).1,(move_size _ _).2.1]
  exact ⟨(F.step k).err_h _,(F.step k).err_star _⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
