import ConformalPhi4.UV.Coupling.Interchange

/-! 有限大小的带调节子全场范数。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

def jetSum (h : ℝ) := ∑ i ∈ range 10, h^i / (i.factorial:ℝ)

lemma jetSum_pos {h : ℝ} (hh : 0 < h) : 0 < jetSum h := by
  exact sum_pos (fun _ _ => by positivity) (nonempty_range_iff.mpr (by decide))

lemma norm_from_mixed {X : Finset Blk} {f : Space X → ℂ} {h κ δ : ℝ}
    (hh : 1 ≤ h) (hd : 0 < δ)
    (hf : ∀ j ∈ range 10, ∀ φ : Space X, ∀ v : Fin j → Space X,
       (∀ i, directionNorm 6 (show 2 ≤ 6 by decide) X (v i) ≤ h) →
         ‖iteratedFDeriv ℝ j f φ v‖ ≤ δ * largeReg κ φ) :
    fieldNorm h κ f ≤ ENNReal.ofReal (jetSum h * δ) := by
  have hn := zero_lt_one.trans_le hh
  refine iSup_le fun φ => ?_
  have hg : 0 < largeReg κ φ := Real.exp_pos _
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hg).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul (mul_pos (jetSum_pos hn) hd).le,jetSum,sum_mul,sum_mul,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  unfold fieldJet activityJet
  refine sum_le_sum fun j hj => ?_
  rw [mul_assoc,ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_of_nonneg_left (iSup_le fun v => ENNReal.ofReal_le_ofReal ?_) zero_le
  exact hf j hj φ _ (fun i => (v i).property.trans hh)

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell}

theorem average_limit (ht : O.Ten) (h : Higher O) (hj : ReferenceShell O D J)
    (hg : O.S.D.g = D.bump) (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k in atTop, ∀ X, IsPoly P.L 0 X → X.card ≤ n →
      fieldNorm O.S.rg.h (2*P.κ) (difference O J k X) ≤ ENNReal.ofReal δ := by
  let c := jetSum O.S.rg.h
  have hc : 0 < c := jetSum_pos O.hpos
  have hh : 1 ≤ O.S.rg.h := (by norm_num : (1:ℝ) ≤ 30).trans O.S.width
  have he := (eventually_all_finset (range 10)).mpr fun j hj' =>
    mixed_bound ht h hj hg n (show j ≤ 9 by have := mem_range.mp hj'; omega) (div_pos hd hc)
  filter_upwards [he] with k hk X hx hn
  refine (norm_from_mixed hh (div_pos hd hc) (f := difference O J k X) (κ := 2*P.κ)
    (fun j hj => hk j hj X hx hn)).trans_eq ?_
  rw [mul_div_cancel₀ _ hc.ne']

end
end ConformalPhi4.Flow.FC.UV.Coupling
