import ConformalPhi4.TheoremDImages

/-! The white noise representation of the bare band, before periodization. -/

open MeasureTheory Set
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section

variable (D : DCutoff) (Δ : ℝ) {s : ℝ}

def pulse (x : R3) (p : ℝ × R3) : ℝ := p.1 ^ (Δ+1) * D.g (p.1 • (x-p.2))

lemma even_g (x : R3) : D.g (-x) = D.g x := D.radial (LinearIsometryEquiv.neg ℝ) x

lemma pulse_support (hs : 0 < s) {x : R3} {p : ℝ × R3} (hp : s ≤ p.1)
    (h : D.pulse Δ x p ≠ 0) : ‖x-p.2‖ ≤ 1/(2*s) := by
  have hh : ‖p.1 • (x-p.2)‖ ≤ 1/2 :=
    le_of_not_gt fun he => h (mul_eq_zero_of_right _ (D.support _ he))
  rw [norm_smul,Real.norm_of_nonneg (hs.le.trans hp)] at hh
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hp (norm_nonneg (x-p.2))]

lemma pulse_pair {t : ℝ} (ht : 0 < t) (x y : R3) :
    (∫ u, D.pulse Δ x (t,u) * D.pulse Δ y (t,u)) =
      t^(2*Δ-1) * D.u (t • (x-y)) := by
  let f := fun v => D.g v * D.g (t • (x-y)-v)
  have he (u : R3) : D.pulse Δ x (t,u) * D.pulse Δ y (t,u) =
      (t^(Δ+1))^2 * f (t • (x-u)) := by
    simp only [pulse,f,← smul_sub,show x-y-(x-u) = -(y-u) by abel,smul_neg,even_g]
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_sub_left_eq_self (fun v => f (t • v)) volume x,
    Measure.integral_comp_smul,show Module.finrank ℝ R3 = 3 by simp,
    abs_of_pos (inv_pos.mpr (pow_pos ht _)),smul_eq_mul,← mul_assoc]
  change _ = _ * ∫ v, f v
  congr 1
  rw [← Real.rpow_mul_natCast ht.le,← Real.rpow_natCast (x := t) (n := 3),
    ← Real.rpow_neg ht.le,← Real.rpow_add ht]
  push_cast; congr 1; ring

def band (s : ℝ) : Set (ℝ × R3) := Ioc s 1 ×ˢ univ

lemma measurable_band (s : ℝ) : MeasurableSet (band s) :=
  measurableSet_Ioc.prod MeasurableSet.univ

theorem pulse_pair_integrable (hs : 0 < s) (x y : R3) :
    IntegrableOn (fun p => D.pulse Δ x p * D.pulse Δ y p) (band s) := by
  let K := Icc s 1 ×ˢ Metric.closedBall x (1/(2*s))
  have hc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hu (z) : ContinuousOn (D.pulse Δ z) K := by
    exact (continuous_fst.continuousOn.rpow_const (fun p hp => Or.inl
      (hs.trans_le hp.1.1).ne')).mul
        (D.smooth.continuous.comp (continuous_fst.smul (continuous_const.sub continuous_snd))).continuousOn
  let F := fun p => D.pulse Δ x p * D.pulse Δ y p
  have hi : IntegrableOn F K := ((hu x).mul (hu y)).integrableOn_compact hc
  have he : (band s).indicator F = (band s ∩ K).indicator F := by
    funext p
    by_cases hp : p ∈ band s
    · by_cases hx : D.pulse Δ x p = 0
      · simp [F,hx,indicator]
      have hK : p ∈ K := ⟨⟨hp.1.1.le,hp.1.2⟩,by
        rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]
        exact D.pulse_support Δ hs hp.1.1.le hx⟩
      rw [indicator_of_mem hp,indicator_of_mem (mem_inter hp hK)]
    · simp [hp]
  rw [← integrable_indicator_iff (measurable_band s)]
  rw [he]
  exact (hi.mono_set inter_subset_right).integrable_indicator
    ((measurable_band _).inter hc.measurableSet)

theorem band_pair (hs : 0 < s) (hs₁ : s ≤ 1) (x y : R3) :
    (∫ p in band s, D.pulse Δ x p * D.pulse Δ y p) = D.P Δ s 1 (x-y) := by
  have hi := D.pulse_pair_integrable Δ hs x y
  unfold band at *
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ] at hi
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ,integral_prod _ hi,
    P,Cov141.PU,intervalIntegral.integral_of_le hs₁]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht => D.pulse_pair Δ (hs.trans ht.1) x y

/-- White noise coordinates whose spatial part falls in one half-open box. -/
def strip (s a : ℝ) (z : Grid) : Set (ℝ × R3) :=
  {p | p.1 ∈ Ioc s 1 ∧ ∀ i, (p.2+shift a z) i ∈ Ico 0 a}

theorem measurable_strip (s a : ℝ) (z : Grid) : MeasurableSet (strip s a z) := by
  have hm (i : Fin 3) : Measurable fun p : ℝ × R3 => (p.2 + shift a z) i :=
    (show Continuous fun p : ℝ × R3 => (p.2 + shift a z) i by fun_prop).measurable
  unfold strip
  simp only [ofPred_and,ofPred_forall]
  exact (measurable_fst measurableSet_Ioc).inter
    (MeasurableSet.iInter fun i => hm i measurableSet_Ico)

variable {a : ℝ} (ha : 0 < a)
include ha

lemma strip_index {z : Grid} {p : ℝ × R3} (hp : p ∈ strip s a z) :
    z = fun i => -⌊p.2 i / a⌋ := by
  funext i
  have hi : 0 ≤ p.2 i + a * (z i:ℝ) ∧ p.2 i + a * (z i:ℝ) < a := hp.2 i
  suffices hn : ⌊p.2 i / a⌋ = -z i by rw [hn,neg_neg]
  rw [Int.floor_eq_iff]
  push_cast
  rw [le_div_iff₀ ha,div_lt_iff₀ ha]
  constructor <;> linarith

lemma strip_union (s : ℝ) : ⋃ z, strip s a z = band s := by
  ext p
  constructor
  · intro h
    obtain ⟨z,hz⟩ := mem_iUnion.mp h
    exact ⟨hz.1,mem_univ _⟩
  · intro hp
    refine mem_iUnion.mpr ⟨fun i => -⌊p.2 i / a⌋,hp.1,fun i => ?_⟩
    change 0 ≤ p.2 i + a * ((-⌊p.2 i / a⌋ : ℤ):ℝ) ∧ p.2 i + a * ((-⌊p.2 i / a⌋ : ℤ):ℝ) < a
    push_cast
    constructor
    · linarith [(le_div_iff₀ ha).mp (Int.floor_le (p.2 i / a))]
    · linarith [(div_lt_iff₀ ha).mp (Int.lt_floor_add_one (p.2 i / a))]

/-- The spatial tiling unfolds the common-image covariance into the full band. -/
theorem strip_pair (hs : 0 < s) (hs₁ : s ≤ 1) (x y : R3) :
    (∑' z, ∫ p in strip s a 0,
      D.pulse Δ (x+shift a z) p * D.pulse Δ (y+shift a z) p) = D.P Δ s 1 (x-y) := by
  have hd : Pairwise (Function.onFun Disjoint (strip s a)) := fun _ _ h =>
    disjoint_left.mpr fun _ hu hv => h ((strip_index ha hu).trans (strip_index ha hv).symm)
  have hi := D.pulse_pair_integrable Δ hs x y
  rw [← D.band_pair Δ hs hs₁]
  rw [← strip_union ha] at hi ⊢
  rw [integral_iUnion (measurable_strip _ _) hd hi]
  refine tsum_congr fun z => ?_
  have : (volume : Measure (ℝ × R3)).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [← integral_indicator (measurable_strip s a z),← integral_indicator (measurable_strip s a 0),
    ← integral_add_right_eq_self _ ((0:ℝ),shift a z)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  have h0 : shift a 0 = 0 := by ext; simp [shift]
  have he : p + ((0:ℝ),shift a z) ∈ strip s a 0 ↔ p ∈ strip s a z := by
    simp only [strip,mem_ofPred,Prod.fst_add,Prod.snd_add,add_zero,h0]
  by_cases hp : p ∈ strip s a z
  · rw [indicator_of_mem (he.mpr hp),indicator_of_mem hp]
    simp only [pulse,Prod.fst_add,Prod.snd_add,add_zero,add_sub_add_right_eq_sub]
  · rw [indicator_of_notMem (mt he.mp hp),indicator_of_notMem hp]

end
end ConformalPhi4.Flow.FC.DCutoff
