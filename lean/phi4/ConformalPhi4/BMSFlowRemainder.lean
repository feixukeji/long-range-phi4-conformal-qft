import ConformalPhi4.BMSProbeJet

/-! B12 的输出余项在 B13 盒和 B14 复直线上的估计。 -/
open scoped ENNReal
namespace ConformalPhi4.BMS.RG
open Tiling Classical
noncomputable section

variable (s : RG)
abbrev F₁ (R : RemainderData s.σ s.hσ) := globalFieldNorm s.L 1 0 s.h s.κ R
abbrev Z₁ (R : RemainderData s.σ s.hσ) := globalZeroNorm s.L 1 0 s.t R
abbrev remLin := s.K₀ * (s.L : ℝ) ^ (-(1 - s.ε) / 2)
abbrev goalR := s.contraction * s.r

theorem goal_pos : 0 < s.goalR := mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast s.Lpos) _) s.rp

structure RemBudget : Prop where
  box : s.Box
  lin : s.remLin ≤ s.contraction / 8
  cross : s.Cₗ * s.gbar ^ (9/4 : ℝ) ≤ s.ε ^ 2
  field : s.ε ^ 2 * (s.Cₗ * s.gbar ^ (3/4 : ℝ)) ≤ s.goalR / 2
  zero : s.Cₗ * s.gbar ^ (11/4 : ℝ) ≤ s.goalR / 2

theorem rem_linear (B : s.RemBudget) :
    ENNReal.ofReal s.remLin * (ENNReal.ofReal (2*s.r) + ENNReal.ofReal (2*s.r)) +
      ENNReal.ofReal (s.goalR / 2) ≤ ENNReal.ofReal s.goalR := by
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal B.lin)
    zero_le) le_rfl)
  have hc : 0 < s.contraction := Real.rpow_pos_of_pos (by exact_mod_cast s.Lpos) _
  have hr := s.rp
  have hm := s.goal_pos
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold goalR
  exact le_of_eq (by ring)

theorem rem_relabel {R : RemainderData s.σ s.hσ} (hR : RemainderClass s.L 1 s.h s.κ s.t R)
    {U : s.Rem} (hU : U.val = relabelRemainder s.L 0 1 R) :
    ENNReal.ofReal ‖U‖ = max (s.E * s.F₁ R) (s.Z₁ R) := by
  rw [s.norm_rem, hU, relabelRemainder_globalFieldNorm s.Lpos _ _ _ hR.smooth,
    relabelRemainder_globalZeroNorm s.Lpos _ _ hR.smooth]

namespace Shell
variable {s} (J : s.Shell)

theorem rem_bd (B : s.RemBudget) (u w : s.Point) (z : ℂ)
    (hz : s.size u + ‖z‖ * s.size w ≤ 2) :
    s.E * s.F₁ (J.step (s.line u w z)).R ≤ ENNReal.ofReal s.goalR ∧
    s.Z₁ (J.step (s.line u w z)).R ≤ ENNReal.ofReal s.goalR := by
  obtain ⟨hf,hz'⟩ := J.H.stepRemainders (1/64) _ J.v (by norm_num) (by norm_num)
    (s.line_adm B.box u w z hz) J.hv
  obtain ⟨hf₀,hz₀⟩ := s.line_bound u w z hz
  constructor
  · refine (mul_le_mul_of_nonneg_left hf (show 0 ≤ s.E from zero_le)).trans ?_
    rw [mul_add, mul_left_comm s.E]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
      (hf₀.trans le_self_add) zero_le) ?_) (s.rem_linear B)
    unfold E
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal B.field
  · have hcross := (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal B.cross)
      (show 0 ≤ s.F (s.line u w z).R from zero_le)).trans hf₀
    exact hz'.trans ((add_le_add (mul_le_mul_of_nonneg_left (add_le_add hz₀ hcross) zero_le)
      (ENNReal.ofReal_le_ofReal B.zero)).trans (s.rem_linear B))

theorem U_bd (B : s.RemBudget) (u : s.Point) (hu : s.size u ≤ 1) : ‖J.flow.U u‖ ≤ s.goalR := by
  have hi := s.input_adm B.box hu
  have hb := J.rem_bd B u u 0 (by rw [norm_zero, zero_mul, add_zero]; linarith)
  rw [s.line_zero] at hb
  apply (ENNReal.ofReal_le_ofReal_iff s.goal_pos.le).mp
  rw [show J.flow.U u = J.update u from rfl, s.rem_relabel (J.rem_out hi) (J.update_val hi)]
  exact max_le hb.1 hb.2

theorem disk_in (B : s.Box) {u : s.Point} (hu : s.size u ≤ 1/4) (w : s.Point) :
    lineDisk (s.size w) ⊆ interior {z : ℂ | s.Adm (s.line u w z)} := by
  apply interior_maximal _ (lineDisk_open _)
  intro z hz
  exact s.line_adm B _ _ _ (by change ‖z‖ * s.size w < 3/2 at hz; linarith)

theorem jet_line (B : s.Box) {u v : s.Point} (hu : s.size u ≤ 1/4) (hv : s.size v ≤ 1/4) :
    JetLine s.L 1 (s.size (v-u)) (fun z => (J.step (s.line u (v-u) z)).R) := by
  constructor
  · rw [s.line_zero]
    exact (J.rem_out (s.input_adm B (by linarith : s.size u ≤ 1))).smooth
  · rw [s.line_one]
    exact (J.rem_out (s.input_adm B (by linarith : s.size v ≤ 1))).smooth
  intro X hX φ j hj f
  have ha := (J.H.stepAnalytic (1/64) (s.input u) (s.direction (v-u)) J.v
    (by norm_num) (by norm_num) J.hv).2.2 X hX φ j hj f
  exact ha.differentiableOn.mono (disk_in B hu _)

theorem norm_update_sub {u v : s.Point} (hu : s.Adm (s.input u)) (hv : s.Adm (s.input v)) :
    ENNReal.ofReal ‖J.flow.U v - J.flow.U u‖ =
      max (s.E * s.F₁ ((J.out v).R - (J.out u).R)) (s.Z₁ ((J.out v).R - (J.out u).R)) := by
  have hsub : RemainderClass s.L 1 s.h s.κ s.t ((J.out v).R - (J.out u).R) :=
    (remainderSpace (hσ := s.hσ) s.L 1 s.h s.κ s.t).sub_mem (J.rem_out hv) (J.rem_out hu)
  apply s.rem_relabel hsub
  change (J.update v).val - (J.update u).val = _
  rw [J.update_val hu, J.update_val hv]
  funext X φ
  by_cases hX : IsPoly s.L 0 X <;> simp [relabelRemainder, hX]

set_option maxHeartbeats 800000 in
theorem U_lip (B : s.RemBudget) (v u : s.Point)
    (hv : s.size v ≤ 1/4) (hu : s.size u ≤ 1/4) :
    ‖J.flow.U v - J.flow.U u‖ ≤ 4 * s.contraction * s.r * s.size (v-u) := by
  by_cases he : s.size (v-u) = 0
  · have heq : v = u := sub_eq_zero.mp (s.size_eq_zero he)
    rw [he, heq, sub_self, mul_zero]
    exact (@norm_zero s.Rem _).le
  have hd := (s.size_nn (v-u)).lt_of_ne (Ne.symm he)
  have hd' := s.size_sub hu hv
  have h := (J.jet_line B.box hu hv).weighted 0 s.h s.κ s.t (E := s.E) ENNReal.ofReal_ne_top
  have hb (z : ℂ) (hz : z ∈ lineDisk (s.size (v-u))) :=
    J.rem_bd B u (v-u) z (by change ‖z‖ * s.size (v-u) < 3/2 at hz; linarith)
  have hf := h.1.trans (probe_bound hd hd' s.goal_pos.le fun z hz => (hb z hz).1)
  have ht := h.2.trans (probe_bound hd hd' s.goal_pos.le fun z hz => (hb z hz).2)
  rw [s.line_zero, s.line_one] at hf ht
  rw [mul_assoc 4]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (by norm_num) s.goal_pos.le) hd.le)).mp
  rw [J.norm_update_sub (s.input_adm B.box (by linarith : s.size u ≤ 1))
    (s.input_adm B.box (by linarith : s.size v ≤ 1))]
  exact max_le hf ht

end Shell
end
end ConformalPhi4.BMS.RG
