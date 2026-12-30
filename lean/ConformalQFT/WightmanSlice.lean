import ConformalQFT.WightmanConvolve

/-! A single complex line through an arbitrary tuple and the real Wick
slice. Its imaginary segment contracts the imaginary spatial coordinates
and the real time coordinates, preserving all the tube margins. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1050000
variable {n : ℕ} {r R : ℝ} {z : Points n}

def companion (w : TubePoint) : R3 := WithLp.toLp 2 ![-(w 0).re,(w 1).im,(w 2).im]

def tilt (t : ℂ) (w : TubePoint) := wick (back w) + t • wick (companion w)
def lineTo (z : Points n) (t : ℂ) : Points n := tilt t ∘ z

lemma line_analytic (z : Points n) (t : ℂ) : AnalyticAt ℂ (lineTo z) t :=
  analyticAt_pi_iff.mpr fun _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)

lemma line_real (z : Points n) (t : ℝ) :
    lineTo z t = rotate (fun i => back (z i) + t • companion (z i)) := by
  funext i j
  change tilt t (z i) j = wick (_+_) j
  fin_cases j <;> simp [tilt,wick]
  ring

lemma line_end (z : Points n) : lineTo z Complex.I = z := by
  funext i j
  change tilt _ (z i) j = _
  fin_cases j <;> apply Complex.ext <;> simp [tilt,back,companion,wick]

def spine := (fun t : ℝ => (t:ℂ)*Complex.I) '' Icc 0 1

lemma spine_zero : (0:ℂ) ∈ spine := ⟨0,left_mem_Icc.mpr zero_le_one,by simp⟩
lemma spine_I : Complex.I ∈ spine := ⟨1,right_mem_Icc.mpr zero_le_one,by simp⟩
lemma spine_connected : IsPreconnected spine :=
  isPreconnected_Icc.image _ (by fun_prop)

lemma tilt_sub (t : ℂ) (a b : TubePoint) : tilt t (a-b) = tilt t a - tilt t b := by
  have h : back (a-b) = back a - back b := by
    ext i; fin_cases i <;> simp [back]
  have h' : companion (a-b) = companion a - companion b := by
    ext i; fin_cases i <;> simp [companion]
    ring
  rw [tilt,h,h',wick_sub,wick_sub,smul_sub,tilt,tilt]
  abel

lemma tilt_step (t : ℂ) (r : ℝ) : tilt t (timeStep r) = timeStep r := by
  funext i
  fin_cases i <;> simp [tilt,back,companion,timeStep,wick]

lemma tilt_time {t : ℂ} (ht : t ∈ spine) (w : TubePoint) :
    ‖tilt t w 0‖ ≤ ‖w 0‖ := by
  obtain ⟨a,ha,rfl⟩ := ht
  have h : tilt (a*Complex.I) w 0 = (a:ℂ)*(w 0).re+(w 0).im*Complex.I := by
    apply Complex.ext <;> simp [tilt,wick,companion,back]
  rw [h]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  nlinarith [mul_le_mul_of_nonneg_right (show a^2 ≤ 1 by nlinarith [ha.1,ha.2])
    (sq_nonneg (w 0).re)]

lemma tilt_upper {t : ℂ} (ht : t ∈ spine) {w : TubePoint} (hw : w ∈ upper) :
    tilt t w ∈ upper := by
  obtain ⟨a,ha,rfl⟩ := ht
  rw [upper_iff] at hw ⊢
  have h : spatial (tilt (a*Complex.I) w) = a*spatial w := by
    simp only [spatial,tilt,back,companion,wick,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    simp
    rw [mul_pow,mul_pow,← mul_add,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.1]
  rw [h,show (tilt (a*Complex.I) w 0).im = (w 0).im by simp [tilt,wick,back,companion]]
  exact (mul_le_of_le_one_left (spatial_nonneg _) ha.2).trans_lt hw

lemma line_buffer (hz : z ∈ buffer n r) {t : ℂ} (ht : t ∈ spine) :
    lineTo z t ∈ buffer n r := by
  constructor
  · intro i
    simpa only [lineTo,Function.comp_apply,tilt_sub,tilt_step] using tilt_upper ht (hz.1 i)
  intro i j hij
  simpa only [lineTo,Function.comp_apply,tilt_sub,tilt_step] using tilt_upper ht (hz.2 i j hij)

lemma line_domain {U : Set ℂ} (ho : IsOpen U) (hs : spine ⊆ U) :
    ∃ D : Set ℂ, IsOpen D ∧ IsPreconnected D ∧ D ⊆ U ∧ 0 ∈ D ∧ Complex.I ∈ D :=
  ⟨connectedComponentIn U 0,ho.connectedComponentIn,isPreconnected_connectedComponentIn,
    connectedComponentIn_subset ..,mem_connectedComponentIn (hs spine_zero),
    spine_connected.subset_connectedComponentIn spine_zero hs spine_I⟩

lemma buffer_identity {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {F G : Points n → H} (hF : AnalyticOnNhd ℂ F (buffer n r))
    (hG : AnalyticOnNhd ℂ G (buffer n r))
    (he : ∀ x ∈ euclideanBuffer n r, F (rotate x) = G (rotate x)) :
    EqOn F G (buffer n r) := by
  intro z hz
  have h : Continuous (lineTo z) := continuous_iff_continuousAt.mpr fun t =>
    (line_analytic z t).continuousAt
  obtain ⟨D,ho,hc,hd,h₀,h₁⟩ := line_domain ((buffer_open n r).preimage h)
    (fun _ ht => line_buffer hz ht)
  have hh : EqOn (F ∘ lineTo z) (G ∘ lineTo z) D := by
    refine identity_real hc h₀ (fun t ht => (hF _ (hd ht)).comp (line_analytic z t))
      (fun t ht => (hG _ (hd ht)).comp (line_analytic z t)) ?_
    have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    filter_upwards [ht.eventually (ho.mem_nhds h₀)] with t ht
    have hm : lineTo z t ∈ buffer n r := hd ht
    rw [line_real] at hm
    simpa only [zero_add,Function.comp_apply,line_real] using he _ (wick_buffer.mp hm)
  simpa only [Function.comp_apply,line_end] using hh h₁

end
end ConformalQFT.Spacetime.Wick
