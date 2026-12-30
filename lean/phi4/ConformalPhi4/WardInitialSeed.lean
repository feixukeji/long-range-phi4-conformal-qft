import ConformalPhi4.WardInitialReg
import ConformalPhi4.WardInitialUnit

/-! Shifted unit and shifted insertions at the starting depth. The
constant is chosen before N and before the orbit point. -/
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

include hc he hu in
theorem unit_bound (n : ℕ) (hb : IsPoly P.L 0 B) :
    let w := unitMark A g m n B
    let a := ENNReal.ofReal (fillPrice P B)
    AtMark A 0 B w ∧ RealData w ∧ large A 0 0 P.κ w ≤ a ∧ Volume.star A 0 0 w ≤ a := by
  intro w a
  obtain ⟨K,hK⟩ := hc.represents n
  have hg := hc.physical_good he n hb
  have hK' : SupportedOnPolymers P.L 0 (fun X => K X) := by
    rw [hK]; exact stepInputK_supported _ (hc.adm n).support
  obtain ⟨i,hi⟩ := hb.1.1
  have hp := hg.pure_anchored hb hi A.radius_pos.le (zero_le_one.trans A.ref_one) P.κp.le
  have hz := hc.unit_rates he n
  rw [← hK] at hz
  have h₁ := hz.1.trans (ENNReal.ofReal_le_ofReal (by linarith [hu.1] : unitField P ε ≤ 1))
  have h₂ := hz.2.trans (ENNReal.ofReal_le_ofReal (by linarith [hu.2] : unitStar P ε ≤ 1))
  unfold w
  rw [unit_eq (K := K) hK]
  refine ⟨⟨?_,?_,fun X => (hp.regular X).add (hg.correction_regular X)⟩,hc.unit_real hK,
    Fill.unit_global_cost hg P.odd hK' hb A.radius_pos.le (.inl rfl)
      (q := some P.κ) (by simpa using P.κp.le) h₁,
    Fill.unit_global_cost hg P.odd hK' hb (zero_le_one.trans A.ref_one) (.inr rfl)
      (q := none) (by simp) h₂⟩
  · intro X hX φ
    rw [BMS.Unit.mark,Pi.add_apply,Pi.add_apply,hp.support X hX φ,
      BMS.Unit.correction_support hb hK' X hX φ,zero_add]
  · intro X hX φ
    rw [BMS.Unit.mark,Pi.add_apply,Pi.add_apply,BMS.Unit.correction_off hX φ,add_zero,
      BMS.Unit.pureWeight,if_neg (fun (h : X = B) => hX (h.symm ▸ subset_rfl))]

lemma shift_support {w : Data A} (ha : AtMark A 0 B w) (H : Sm) :
    AtMark A 0 B (translate A H w) := by
  refine ⟨fun X hx _ => ha.1 _ hx _,fun X hx _ => ha.2.1 _ hx _,fun X => ?_⟩
  unfold translate
  simpa only [add_comm] using (ha.2.2 X).shift (restrictSmooth A.S.rg.σ A.S.rg.hσ X H)

include hs in
theorem realize {w : Data A} {κ : ℝ} (hb : IsPoly P.L 0 B)
    (ha : AtMark A 0 B w) (hh : large A 0 0 κ w ≠ ⊤) :
    ∃ k : Family A, values k = w ∧ Volume.Input A κ B k := by
  let k : Family A := fun X => (ha.2.2 X).choose
  have hk : values k = w := funext fun X => (ha.2.2 X).choose_spec
  refine ⟨k,hk,?_⟩
  rw [Volume.Input,hk]
  exact ⟨hb,ha,hh,ne_top_of_le_ne_top hh (star_le_large A hs w _)⟩

def seed (A : D.Dynamics P ε) (g m : ℝ) (n r : ℕ) (f : Test) :=
  translate A (offset A n f) (unitMark A g m n (blocks r))

def startPrice (D : DCutoff) (P : Plan N) (M : ℝ) (r : ℕ) :=
  shiftCost D P.κ M r * fillPrice P (blocks r)

lemma start_pos (D : DCutoff) (P : Plan N) (M : ℝ) (r : ℕ) : 0 < startPrice D P M r :=
  mul_pos (Real.exp_pos _) (fill_pos _ _)

include hc he hu hs hf hr in
theorem shifted_unit (n : ℕ) :
    let w := seed A g m n r f
    let a := ENNReal.ofReal (startPrice D P M r)
    RealData w ∧ large A 0 0 (2*P.κ) w ≤ a ∧ Volume.star A 0 0 w ≤ a ∧
      ∃ k : Family A, values k = w ∧ Volume.Input A (2*P.κ) (blocks r) k := by
  intro w a
  have hb := blocks_poly P.odd.pos r
  obtain ⟨ha,hre,hb',_⟩ := unit_bound hc he hu n hb
  have hm : large A 0 0 (2*P.κ) w ≤ a := by
    unfold a startPrice
    rw [ENNReal.ofReal_mul (show 0 ≤ shiftCost D P.κ M r from (Real.exp_pos _).le)]
    exact (move_large 0 ha (fun _ hx => offset_reg A n hf hr hx)).trans
      (mul_le_mul_of_nonneg_left hb' zero_le)
  exact ⟨fun X φ => hre X _,hm,(star_le_large A hs w _).trans hm,
    realize hs hb (shift_support ha _) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm)⟩

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
