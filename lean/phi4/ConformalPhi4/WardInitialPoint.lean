import ConformalPhi4.WardInitialSeed
import ConformalPhi4.WardFillRestore

/-! Outside the initial source box translation fixes the field on
the insertion support. The remaining initial contact carries a full
distance factor even after the shift. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Volume EndPoint Classical
set_option maxHeartbeats 1300000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m R M : ℝ} {A : D.Dynamics P ε} {B X : Finset Blk} {r n : ℕ} {f : Test}
  {j : E3 → ℝ} {L : ℕ} {k : Family A}
open BMS.Reality FSp
variable (hc : A.Critical g m) (he : P.A*ε ≤ 1) (hu : UnitsSmall P ε)
  (hs : P.starCost * ε^(9/4:ℝ) ≤ 1) (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ))
variable {y : Blk} {d : ℝ} (hy : y.lev = 0)

include hf hr in
lemma offset_zero (A : D.Dynamics P ε) (n : ℕ) (hX : Level X)
    (hd : Disjoint X (blocks r)) :
    restrictSmooth A.S.rg.σ A.S.rg.hσ X (offset A n f) = 0 := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  funext x
  apply WithLp.ofLp_injective
  funext a
  change smoothL2 x.val (pa a.val (offset A n f)) = 0
  have hz : ‖smoothL2 x.val (pa a.val (offset A n f))‖ ^ 2 = 0 := by
    rw [smoothL2_norm_sq]
    exact offset_off A n hf hr (hX _ x.property) (disjoint_left.mp hd x.property) a.val
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

include hf hr in
lemma unchanged (n : ℕ) (v : A.V y) (ha : Polymer.Apart (Tch P.L) X (blocks r)) :
    translate A (offset A n f) v.val X = v.val X := by
  funext φ
  by_cases h : IsPoly P.L 0 X
  · have hd := disjoint_left.mpr (fun i hi h' => ha i hi i h' (tch_refl P.odd.pos i))
    rw [translate,offset_zero hf hr A n h.2 hd,add_zero]
  rw [translate,(Anchored.spec v).support _ h _,(Anchored.spec v).support _ h _]

include hf hr in
lemma shift_correction (n : ℕ) (v : A.V y) :
    translate A (offset A n f) v.val - v.val =
      translate A (offset A n f) (mask A y (blocks r) v).val - (mask A y (blocks r) v).val := by
  funext X φ
  by_cases h : Polymer.Apart (Tch P.L) X (blocks r)
  · rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,unchanged hf hr n v h,
      unchanged hf hr n _ h,sub_self,sub_self]
  simp only [Pi.sub_apply,translate,mask_val,if_neg h]

def firstJoin (A : D.Dynamics P ε) (g m : ℝ) (n r : ℕ) (f : Test) (v : A.V y) :=
  translate A (offset A n f) (contact A g m n (blocks r) v.val)

include hc he hu hs hf hr hy in
theorem first_join (n : ℕ) (v : A.V y) (hd : d = 0 ∨ BlockGap (blocks r) {y} d)
    (hv : large A 0 1 P.κ v.val ≠ ⊤) :
    let F := firstJoin A g m n r f v
    let c := ENNReal.ofReal (startPrice D P M r * (2:ℝ)^(-d/2)) * large A 0 1 P.κ v.val
    AtMark A 0 (blocks r ∪ {y}) F ∧ large A 0 0 (2*P.κ) F ≤ c ∧ Volume.star A 0 0 F ≤ c ∧
      ∃ u : Family A, values u = F ∧ Volume.Input A (2*P.κ) (blocks r) u := by
  intro F c
  have hb := blocks_poly P.odd.pos r
  have h := contact_support hc hb he n v
  have hh := (contact_cost hc hb hy he hu n v (by norm_num : (-1:ℝ) ≤ 0) le_rfl hd).1
  rw [zero_add] at hh
  have ha : AtMark A 0 (blocks r ∪ {y}) F := shift_support h _
  have hh' : large A 0 0 (2*P.κ) F ≤ c := by
    refine (move_large 0 h (fun _ hx => offset_reg A n hf hr hx)).trans
      ((mul_le_mul_of_nonneg_left hh zero_le).trans_eq ?_)
    unfold c startPrice
    rw [← mul_assoc,← ENNReal.ofReal_mul (show 0 ≤ shiftCost D P.κ M r from (Real.exp_pos _).le),
      mul_assoc]
  have hb' : AtMark A 0 (blocks r) F :=
    ⟨ha.1,fun X hx => ha.2.1 X (fun h => hx (subset_union_left.trans h)),ha.2.2⟩
  exact ⟨ha,hh',(star_le_large A hs F _).trans hh',
    realize hs hb hb' (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv) hh')⟩

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
