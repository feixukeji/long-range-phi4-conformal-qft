import ConformalPhi4.UV.Coupling.Average

/-! 提取二次项和四次项所需的零、二、四阶平均导数比较。 -/
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {j : ℕ}

def gap (O : Orbit P ε) (X : Finset Blk) (j k : ℕ) (ζ : Sm) :=
  jet O k X j (linked O k ζ) - jet O k X j ζ

lemma gap_le (O : Orbit P ε) (hx : IsPoly P.L 0 X) (hj : j < 9) (ζ : Sm)
    (r : ℝ) (hr : 0 < r) : ∀ᶠ k in atTop, ‖gap O X j k ζ‖ ≤
      r * jetPrice O.S.rg.h (remCost O) j * both O X k ζ := by
  filter_upwards [(linked_dir O ζ X).eventually_le_const hr] with k hk
  obtain ⟨F,hF⟩ := (O.adm k).regular X hx
  have hb := rem_bound O k hx
  unfold gap jet sample both weight
  rw [← hF] at hb ⊢
  erw [iteratedDeriv_affine F.smooth _ _ hj.le,iteratedDeriv_affine F.smooth _ _ hj.le]
  rw [map_sub] at hk
  exact jet_motion F O.hpos P.κp.le (remCost_nn O) hb hj _ _ (fun _ => test X)
    (fun _ => test_bound O X) hr hk

theorem jet_limit (h : Second O) (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump)
    (hx : IsPoly P.L 0 X) (hj' : j < 9) :
    Tendsto (fun k => readJet O (O.J k) k X j - readJet O J k X j) atTop (𝓝 0) := by
  have := J.M.probability
  have hw (k) : Measurable (both O X k) :=
    (weight_meas _ _).add ((weight_meas _ _).comp (smooth_meas _ _))
  have hm (k) := jet_meas O k hx hj'.le
  have hu (k) : Measurable (gap O X j k) := ((hm k).comp (smooth_meas _ _)).sub (hm k)
  have hb (k ζ) : ‖gap O X j k ζ‖ ≤ j.factorial * remCost O * both O X k ζ := by
    unfold gap both
    rw [add_comm,mul_add]
    exact (norm_sub_le _ _).trans (add_le_add (jet_bound O k hx hj'.le _) (jet_bound O k hx hj'.le _))
  have hp (k ζ) : 0 < both O X k ζ := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have ht := weighted_limit hu hw hp (both_sq h hj hg hx) hb (gap_le O hx hj')
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hi := jet_int O (O.J k) k hx hj'.le
  have hl : Measurable (linked O k) := smooth_meas _ _
  have he : J.M.P.map (linked O k) = (O.J k).M.P := hj.coupled hg hk.ne'
  rw [← he] at hi
  rw [jet_eq O (O.J k) k hx hj'.le,jet_eq O J k hx hj'.le,← he,integral_map hl.aemeasurable
    (hm k).aestronglyMeasurable]
  erw [← integral_sub (hi.comp_measurable hl) (jet_int O J k hx hj'.le)]
  rfl

end
end ConformalPhi4.Flow.FC.UV.Coupling
