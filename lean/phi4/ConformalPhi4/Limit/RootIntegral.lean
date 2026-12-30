import ConformalPhi4.Limit.BoxJet

/-! 带线性空间权的根积分。这里先做相减后的可积性估计。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Classical
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C : ℝ} {A : D.Dynamics P ε} {X : Finset Blk} {i : ℕ}

local instance (x : Blk) : MeasurableSpace (BlockL2 x) := borel _
local instance (x : Blk) : BorelSpace (BlockL2 x) := ⟨rfl⟩
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
lemma rootActivity_meas (A : D.Dynamics P ε) (w : Data A) (j : ℕ) (X : Finset Blk) :
    Measurable fun z => rootActivity A w z j X := by
  let (x : Blk) : SecondCountableTopology (BlockL2 x) := Lp.SecondCountableTopology
  have h := (restrictSmooth_measurable A.S.rg.σ A.S.rg.hσ X).comp (rootDir_meas D)
  exact ((map_continuous (iteratedFDeriv ℝ j (w X) 0)).comp (continuous_pi fun _ => continuous_id)).measurable.comp h

lemma Terminal.root_meas (ht : Terminal A g μ C i) (he : C*ε < 1)
    (hc : A.Critical g μ) (w : Data A) (j : ℕ) :
    Measurable (fun z => rootRead A g μ i j z w) := by
  have : Countable Blk := Function.Injective.countable (f := fun x : Blk => (x.lev,x.pos))
    (fun _ _ h => Blk.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  refine Complex.continuous_re.measurable.comp
    (Measurable.tsum (f := fun X z => rootReadTerm A g μ i j z w X) fun X => ?_)
  by_cases hx : IsPoly P.L 0 X ∧ origin 0 ∈ X
  · simp only [rootReadTerm,if_pos hx]
    refine ((rootActivity_meas A w j X).mul_const _).add ?_
    by_cases hj : j = 2
    · simp only [if_pos hj]; exact (ht.hole_meas he hc hx.1 hx.2).const_mul _
    simp only [if_neg hj]; exact measurable_const
  simp only [rootReadTerm,if_neg hx]; exact measurable_const

lemma rootSource_meas (D : DCutoff) {L : ℕ} (hL : 1 ≤ L) (Δ : ℝ) {f : Test}
    (hf : HasCompactSupport f) (m : ℕ) : Measurable (rootSource D L Δ f m) := by
  have hj : Ward1.BC (sourceAt L Δ (f ∘ euclid) m) := by
    induction m with
    | zero => exact Ward1.BC.ofCont (sm_cont (raw f)) (raw_compact hf)
    | succ i ih =>
      rw [sourceAt_succ]
      exact nextSource_BC (by exact_mod_cast hL : 0 < (L:ℝ)) _ ih
  exact (FluctuationLaw.smearSource_measurable hj).comp (rootDir_meas D)

def rootIntegrand (D : DCutoff) (l α : ℝ) (b : R3) (F : E3 → ℝ) (z : E3) :=
  (rootNorm D)^2 * coeff α b (l • euclid z) * F z

def rootPrice (D : DCutoff) (α : ℝ) (b : R3) :=
  (rootNorm D)^2 * (|α| + 2*‖b‖) * 2 * ∫ z : E3, (1+‖z‖) * spaceWeight z

lemma rootPrice_nn (D : DCutoff) (α : ℝ) (b : R3) : 0 ≤ rootPrice D α b :=
  mul_nonneg (by positivity) (integral_nonneg fun z => mul_nonneg (by positivity) (spaceWeight_pos z).le)

lemma euclid_bound (z : E3) : ‖euclid z‖ ≤ 2 * ‖z‖ := by
  rw [EuclideanSpace.norm_eq]
  have h1 (i) : ‖euclid z i‖ ^ 2 ≤ ‖z‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) 2
  refine (Real.sqrt_le_sqrt ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h1 i).trans
    (show _ ≤ (2 * ‖z‖)^2 by simp; nlinarith [sq_nonneg ‖z‖]))).trans_eq (Real.sqrt_sq (by positivity))

theorem root_integral (D : DCutoff) {l B : ℝ} (hl : 1 ≤ l) (α : ℝ) (b : R3)
    {F : E3 → ℝ} (hm : Measurable F) (hb : ∀ z, |F z| ≤ B * spaceWeight z) :
    Integrable (rootIntegrand D l α b F) ∧
      |∫ z, rootIntegrand D l α b F z| ≤ rootPrice D α b * l * B := by
  let M := (rootNorm D)^2 * (|α| + 2*‖b‖) * 2 * l * B
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hb 0)) (spaceWeight_pos _)
  have h (z) : ‖rootIntegrand D l α b F z‖ ≤ M * ((1+‖z‖) * spaceWeight z) := by
    rw [rootIntegrand,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
    have hv := (coeff_growth hl α b (euclid z)).trans (mul_le_mul_of_nonneg_left
      (by linarith [euclid_bound z] : 1+‖euclid z‖ ≤ 2*(1+‖z‖)) (by positivity))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hv (sq_nonneg _)) (hb z) (abs_nonneg _)
      (by positivity)).trans_eq (by unfold M; ring)
  have hi := weight_integrable.const_mul M
  have hc : Continuous (fun z => (rootNorm D)^2 * coeff α b (l • euclid z)) := by
    unfold coeff; fun_prop
  refine ⟨hi.mono' (hc.measurable.mul hm).aestronglyMeasurable (ae_of_all _ h),?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ h)).trans_eq ?_
  rw [integral_const_mul]; unfold rootPrice M; ring

theorem root_exhaust {F : E3 → ℝ} (hi : Integrable F) :
    Tendsto (fun q : ℕ => -(∫ z in Metric.closedBall (0:E3) q, F z) / 2) atTop
      (𝓝 (-(∫ z, F z)/2)) := by
  have he : (⋃ q : ℕ, Metric.closedBall (0:E3) q) = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨q,hq⟩ := exists_nat_gt (dist z 0)
    exact Set.mem_iUnion.mpr ⟨q,Metric.mem_closedBall.mpr hq.le⟩
  have h := tendsto_setIntegral_of_monotone (s := fun q : ℕ => Metric.closedBall (0:E3) q)
    (fun _ => Metric.isClosed_closedBall.measurableSet)
    (fun _ _ h => Metric.closedBall_subset_closedBall (by exact_mod_cast h)) hi.integrableOn
  rw [he,setIntegral_univ] at h
  exact h.neg.div_const 2

end
end ConformalPhi4.Limit
