import ConformalPhi4.Point.SeedGap

/-! 共同源下两次首步之差。大场只需一致有界，零场差才需要 ε。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
noncomputable section
open BMS Tiling Classical Volume EndPoint FSp Initial
set_option maxHeartbeats 2300000
set_option maxRecDepth 5400
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B T a b c : ℝ} {A : D.Dynamics P ε} {X : Finset Blk} {n : ℕ}
  {F : Frame A g μ C B} {U : PairPlan P} {j : E3 → ℝ}

lemma large_difference {v w : Data A} (hv : AtMark A 0 X v) (hw : AtMark A 0 X w)
    (κ : ℝ) :
    Volume.large A 0 0 κ (v-w) ≤ Volume.large A 0 0 κ v + Volume.large A 0 0 κ w := by
  unfold Volume.large globalFieldNorm
  refine (polymerNorm_mono_poly ?_).trans (polymerNorm_add_le _ _ _ _ _)
  intro Y _
  refine fieldNorm_le_of_jet fun φ => ?_
  rw [Pi.add_apply,add_mul]
  exact (Joint.jet_sub (hv.2.2 Y) (hw.2.2 Y) _ _).trans (add_le_add
    (fieldJet_le_fieldNorm_mul ..) (fieldJet_le_fieldNorm_mul ..))

def gapPrice (U : PairPlan P) (T a b : ℝ) :=
  max (stepPrice U T * (U.src.K₂ * (a + P.starCost * b))) (stepPrice U T * b)

lemma gapPrice_nn (U : PairPlan P) (T a : ℝ) (hb : 0 ≤ b) : 0 ≤ gapPrice U T a b :=
  (mul_nonneg (step_pos U T).le hb).trans (le_max_right ..)

lemma charge_diff (U : PairPlan P) {w : Family A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : Volume.star A 0 0 (values w) ≤ ENNReal.ofReal (a*ε))
    (hl : Volume.large A 0 0 (2*P.κ) (values w) ≤ ENNReal.ofReal b) :
    U.charge A w ≤ ENNReal.ofReal (U.src.K₂ * (a + P.starCost * b) * ε) := by
  have h := A.S.small.range.1
  have ht := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have he : ε^(9/4:ℝ) ≤ ε := by
    simpa using Real.rpow_le_rpow_of_exponent_ge h ht (by norm_num : (1:ℝ) ≤ 9/4)
  have hp := starCost_nn P
  have hn := (Real.rpow_nonneg h.le (9/4:ℝ))
  have hc := ENNReal.ofReal_le_ofReal (A.S.ratio.trans (mul_le_mul_of_nonneg_left he hp))
  refine (mul_le_mul_of_nonneg_left (add_le_add hs (mul_le_mul hc hl zero_le zero_le))
    (zero_le (a := ENNReal.ofReal U.src.K₂))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul U.src.kp.le]
  congr 1
  ring

theorem advance_gap (G : F.Context U) {p q : Family A}
    (hp : Volume.Input A (2*P.κ) X p) (hq : Volume.Input A (2*P.κ) X q)
    (hj : Located X j) (ht : mass j ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : Volume.star A 0 0 (values p-values q) ≤ ENNReal.ofReal (a*ε))
    (hl : Volume.large A 0 0 (2*P.κ) (values p-values q) ≤ ENNReal.ofReal b)
    {v w : A.RealV} (hv : v.val.val = advance A g μ n j (values p))
    (hw : w.val.val = advance A g μ n j (values q))
    (hh : Anchored.size (v-w).val ≤ stepPrice U T * b) :
    A.combined (v-w).val ≤ gapPrice U T a b * ε := by
  have he := A.S.small.range.1
  have hε := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₀ := F.small.2.trans (pow_le_one₀ he.le hε)
  obtain ⟨k,hk,hk'⟩ := realize h₀ hp.1 (mark_sub hp.2.1 hq.2.1)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl)
  rw [← hk] at hs hl
  have hz := (G.star_step hk' hj ht n).trans
    (mul_le_mul_of_nonneg_left (charge_diff U ha hb hs hl) zero_le)
  have heq : shellImage A g μ n j (values k) = (v-w).val.val := by
    rw [Submodule.coe_sub,Submodule.coe_sub,hv,hw,shellImage,
      G.ready.source.subtract F.critical hk' hj.1 ht hp hq hk n,map_sub]
    rfl
  rw [heq,← ENNReal.ofReal_mul (step_pos U T).le,← mul_assoc] at hz
  refine max_le ?_ ?_
  · refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (gapPrice_nn U T a hb) he.le)).mp ?_
    rw [Anchored.star_eq]
    exact hz.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left ..) he.le))
  rw [mul_comm (gapPrice ..)]
  exact mul_le_mul (by nlinarith : ε^2 ≤ ε) (hh.trans (le_max_right ..)) (apply_nonneg _ _) he.le

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
