import ConformalQFT.WightmanCore

/-! Uniform control near the identity for all finite words. Compactness
is needed for two sites and a direction, independently of the number of
insertions. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Projective
open Wick
noncomputable section
set_option maxHeartbeats 1300000
variable {A : Motion} {δ : ℝ} {n : ℕ} {z : Points n}

def disk := Metric.closedBall (0:TubePoint) (‖pole‖+1)
lemma disk_compact : IsCompact disk := isCompact_closedBall _ _
lemma disk_zero : (0:TubePoint) ∈ disk := Metric.mem_closedBall_self (by positivity)

def control (A : Motion) (v : TubePoint) (t : ℂ) (a b : TubePoint) :=
  bil (pathAxis A t) (pathAxis A t) ≠ 0 ∧
    0 < (denom (pathMap A t) 0).re ∧
    0 < (denom (pathMap A t) (tilt t a)).re ∧
    secant (pathMap A t) (tilt t a) (tilt t b) (tilt t v) ∈ upper

private lemma control_near (t : ℂ) (a b : TubePoint) :
    ∀ᶠ q : (Motion × TubePoint) × ℂ × TubePoint × TubePoint in 𝓝 ((1,pole),t,a,b),
      control q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2 := by
  let X := (Motion × TubePoint) × ℂ × TubePoint × TubePoint
  let x : X := ((1,pole),t,a,b)
  let M (q : X) := q.1.1
  let T (q : X) := q.2.1
  let f (q : X) := tilt (T q) q.2.2.1
  let g (q : X) := tilt (T q) q.2.2.2
  let h (q : X) := tilt (T q) q.1.2
  have hM : ContinuousAt M x := continuous_fst.fst.continuousAt
  have hT : ContinuousAt T x := continuous_snd.fst.continuousAt
  have hf : Continuous f := cont_tilt continuous_snd.fst continuous_snd.snd.fst
  have hg : Continuous g := cont_tilt continuous_snd.fst continuous_snd.snd.snd
  have hh : Continuous h := cont_tilt continuous_snd.fst continuous_fst.snd
  have hA := cont_axis hM hT
  have hL := joint_path hM rfl hT
  have h₁ (u : TubePoint) : denom (pathMap (M x) (T x)) u = 1 := by
    change denom (pathMap 1 t) _ = _
    simp
  have hd (u : TubePoint) : denom (pathMap (M x) (T x)) u ≠ 0 := by rw [h₁]; exact one_ne_zero
  have h₂ {u : X → TubePoint} (hu : ContinuousAt u x) :
      ∀ᶠ q in 𝓝 x, 0 < (denom (pathMap (M q) (T q)) (u q)).re :=
    ((Complex.continuous_re.tendsto _).comp (hL.den hu).tendsto).eventually
      (lt_mem_nhds (by simp [h₁]))
  have ha : bil (pathAxis (M x) (T x)) (pathAxis (M x) (T x)) ≠ 0 := by
    rw [show M x = 1 from rfl,pathAxis,axis_one]; exact normal_one
  have hs := hL.diff hf hg hh (hd _) (hd _)
  exact ((cont_bil hA hA).eventually_ne ha).and ((h₂ continuousAt_const).and
    ((h₂ hf.continuousAt).and (hs.eventually (upper_open.mem_nhds (by
      change secant (pathMap 1 t) _ _ (tilt t pole) ∈ upper
      rw [path_identity,secant_id,tilt_step]
      exact step_upper)))))

def uniform (δ : ℝ) (A : Motion) :=
  bil (normal A) (normal A) ≠ 0 ∧
    ∀ v ∈ Metric.ball pole δ, act (extend A) v ∈ upper ∧
      ∀ t ∈ spine, ∀ a ∈ disk, ∀ b ∈ disk, control A v t a b

lemma uniform_near :
    ∃ δ ∈ Ioc (0:ℝ) 1, Metric.ball pole δ ⊆ upper ∧ ∀ᶠ A in 𝓝 (1:Motion), uniform δ A := by
  have h : ∀ᶠ p : Motion × TubePoint in 𝓝 (1,pole),
      ∀ q ∈ spine ×ˢ disk ×ˢ disk, control p.1 p.2 q.1 q.2.1 q.2.2 :=
    (spine_compact.prod (disk_compact.prod disk_compact)).eventually_forall_of_forall_eventually
      (fun q _ => control_near q.1 q.2.1 q.2.2)
  have h₁ : ContinuousAt (fun p : Motion × TubePoint => act (extend p.1) p.2) (1,pole) :=
    (joint_motion continuousAt_fst).image continuousAt_snd (by simp)
  have h₂ : ∀ᶠ p : Motion × TubePoint in 𝓝 (1,pole),
      p.2 ∈ upper ∧ act (extend p.1) p.2 ∈ upper :=
    (continuousAt_snd.eventually (upper_open.mem_nhds step_upper)).and
      (h₁.eventually (upper_open.mem_nhds (by simpa using step_upper)))
  have h₃ := h₂.and h
  rw [nhds_prod_eq] at h₃
  obtain ⟨U,hU,D,hD,hUD⟩ := mem_prod_iff.mp h₃
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp hD
  let δ := min d 1
  have hδ : Metric.ball pole δ ⊆ D := (Metric.ball_subset_ball (min_le_left ..)).trans hd'
  refine ⟨δ,⟨lt_min hd one_pos,min_le_right ..⟩,fun v hv =>
    (@hUD (1,v) ⟨mem_of_mem_nhds hU,hδ hv⟩).1.1,?_⟩
  have hn := cont_normal (continuousAt_id (x := (1:Motion)))
  filter_upwards [hU,(cont_bil hn hn).eventually_ne normal_one] with A hA hB
  refine ⟨hB,fun v hv => ?_⟩
  have h' := @hUD (A,v) ⟨hA,hδ hv⟩
  exact ⟨h'.1.2,fun t ht a ha b hb => h'.2 (t,a,b) ⟨ht,ha,hb⟩⟩

lemma uniform.safe_line (hu : uniform δ A) (hd : 0 < δ) (hz : z ∈ tube n) (hc : z ∈ directed n δ)
    (hb : ∀ i, z i ∈ disk) : spine ⊆ safe A z := by
  intro t ht
  have h := (hu.2 pole (Metric.mem_ball_self hd)).2 t ht
  have h₀ := h 0 disk_zero 0 disk_zero
  have hp : valid (pathMap A t) (lineTo z t) :=
    fun i => (h _ (hb i) 0 disk_zero).2.2.1
  refine ⟨h₀.1,h₀.2.1,line_tube hz ht,hp,?_⟩
  intro i j hij
  obtain ⟨s,hs,v,hv,he⟩ := hc i j hij
  have hd' : lineTo z t j-lineTo z t i = s • tilt t v := by
    simp only [lineTo,Function.comp_apply,← tilt_sub,he,tilt_smul]
  have h' := ((hu.2 v hv).2 t ht _ (hb i) _ (hb j)).2.2.2
  change act (pathMap A t) (lineTo z t j)-act (pathMap A t) (lineTo z t i) ∈ upper
  rw [act_diff (pos_ne (hp i)) (pos_ne (hp j)) hd']
  exact upper_smul h' hs

lemma uniform.image (hu : uniform δ A) (hd : δ ∈ Ioc (0:ℝ) 1) (hb : Metric.ball pole δ ⊆ upper)
    (hz : z ∈ core n δ) : valid (extend A) z ∧ mapped (extend A) z ∈ buffer n 0 := by
  have h := hu.safe_line hd.1 (in_buffer.mp (core_subset hb hz)).2 hz.1
    (fun i => mem_closedBall_zero_iff.mpr (core_bound hd.2 hz i)) spine_I
  obtain ⟨_,_,_,hp,ht⟩ := h
  rw [line_end,path_end hu.1] at hp ht
  exact ⟨hp,in_buffer.mpr ⟨fun i => (hu.2 _ (hz.2 i)).1,ht⟩⟩

end
end ConformalQFT.Spacetime.Projective
