import ConformalPhi4.WardProbeAmplitude

/-! Calibration after the comparison with the one-step Gaussian.
All margins are taken before choosing a depth. -/
open MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Classical
set_option maxHeartbeats 1400000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε R M : ℝ} {A : D.Dynamics P ε} {r n : ℕ} {f : Test}
open Abstract (Column Sample WickProbe)

def testWeight (P : Plan N) (D : DCutoff) (M : ℝ) := max 1 (amplitudeBound D P M)

variable {C a s K B : ℝ} {W : ℕ → ℕ → R3 → ℝ}
    (h : Probe D P f R M a) (hc : 1 < C) (hs : 0 < s)
    (hw : WickProbe ε C (missing A) (probeMean A f) W)

lemma probe_weight (hf : BoundedTest R M f) (j : Column) (n : ℕ) (x : R3) :
    |j.weight (probeMean A f n x)| ≤ testWeight P D M := by
  cases j
  · exact (probe_small A hf n x).trans (le_max_right _ _)
  · exact abs_one.trans_le (le_max_left _ _)
  · exact abs_one.trans_le (le_max_left _ _)

lemma weight_cont (j : Column) (n : ℕ) :
    Continuous (fun x => j.weight (probeMean A f n x)) := by
  cases j
  · exact probe_cont A f n
  · exact continuous_const
  · exact continuous_const

include h hc hw in
lemma Probe.response_integrable (j : Column) (n : ℕ) (hm : AEStronglyMeasurable (W j.index n) volume) :
    Integrable (fun x => j.weight (probeMean A f n x) * W j.index n x) := by
  let t := testWeight P D M
  have h₀ := gaussian_integrable A h.test.compact n j
  refine (h₀.norm.add ((Abstract.integrable_tail hc).const_mul (t * (C*ε^(1/4:ℝ))))).mono'
    ((weight_cont _ _).aestronglyMeasurable.mul hm) (Eventually.of_forall fun x => ?_)
  let z := j.weight (probeMean A f n x)
  let v := j.gaussian (missing A) (probeMean A f n x)
  change ‖z * W j.index n x‖ ≤ ‖z * v‖ + t * (C*ε^(1/4:ℝ)) * Real.exp (-‖x‖/C)
  refine (norm_le_norm_add_norm_sub (z*v) (z * W j.index n x)).trans
    (add_le_add le_rfl ?_)
  rw [norm_sub_rev,← mul_sub,Real.norm_eq_abs,abs_mul,mul_assoc t]
  have ht := probe_weight (A := A) h.test j n x
  exact mul_le_mul ht (hw.error j n x) (abs_nonneg _) ((abs_nonneg _).trans ht)

def tailCharge (P : Plan N) (D : DCutoff) (M C s : ℝ) :=
  s * (testWeight P D M * C * ∫ x : R3, Real.exp (-‖x‖/C))

def ProbeRoom (P : Plan N) (D : DCutoff) (M C s a K B ε : ℝ) :=
  s*a/2 + K*ε^(1/3:ℝ) + B*ε^(1/2:ℝ) + tailCharge P D M C s * ε^(1/4:ℝ) ≤ s*a

include h hs in
theorem Probe.room (C K B : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ProbeRoom P D M C s a K B ε := by
  have ha := h.pos
  filter_upwards [Abstract.probe_margin K (tailCharge P D M C s) B
    (by positivity : 0 < s*a/2)] with ε he
  exact he _ (by linarith)

def Probe.sample (h : Probe D P f R M a) (hc : 1 < C) (hs : 0 < s)
    (hw : WickProbe ε C (missing A) (probeMean A f) W)
    (j : Column) (Z : ℕ → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (W j.index n) volume)
    (hi : ∀ n, |Z n - s * ∫ x, j.weight (probeMean A f n x) * W j.index n x| ≤ B * ε^(1/2:ℝ))
    (hp : ProbeRoom P D M C s a K B ε) :
    Sample j ε Z (s*a/2 + K*ε^(1/3:ℝ)) where
  C := C
  M := testWeight P D M
  δ := missing A
  scale := s
  extra := B * ε^(1/2:ℝ)
  H := probeMean A f
  W := W
  cp := hc
  sp := hs
  wick := hw
  weight := probe_weight h.test j
  actual n := h.response_integrable hc hw j n (hm n)
  gaussian n := gaussian_integrable A h.test.compact n j
  identify := hi
  shell n := by
    have hl := mul_le_mul_of_nonneg_left (h.lower A n j) hs.le
    refine le_trans ?_ hl
    unfold ProbeRoom tailCharge at hp
    linarith only [hp]

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
