import ConformalQFT.WightmanUniform

/-! The common region overlaps its image in an open set at every word
length. Input points may be chosen on a short vertical interval. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Projective
open Wick
noncomputable section
set_option maxHeartbeats 1300000
variable {A : Motion} {δ : ℝ} {n : ℕ} {z : Points n}

def seed (d : ℝ) (n : ℕ) (i : Fin n) := 1 + d*ticks i/(n+1)
def reference (d : ℝ) (n : ℕ) : Points n := timeStep ∘ seed d n

lemma seed_mem (hd : 0 < δ) (i : Fin n) : seed δ n i ∈ Ioc (1:ℝ) (1+δ) := by
  have h : 0 < ticks i := by linarith [ticks_pos i]
  refine ⟨lt_add_of_pos_right _ (by positivity),add_le_add_right ?_ _⟩
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left ((ticks_le i).trans (le_add_of_nonneg_right zero_le_one)) hd.le

lemma seed_mono (hd : 0 < δ) : StrictMono (seed δ n) := by
  intro i j hij
  have h : ticks i < ticks j := by linarith [ticks_gap hij]
  unfold seed
  gcongr

lemma reference_diff (d : ℝ) (i j : Fin n) : reference d n j - reference d n i =
    (seed d n j-seed d n i) • pole := by
  rw [sub_smul,← timeStep_smul,← timeStep_smul]
  rfl

def overlap (A : Motion) (n : ℕ) (δ : ℝ) :=
  {z ∈ core n δ | valid (extend A) z ∧ mapped (extend A) z ∈ core n δ}

lemma valid_open (L : End) (n : ℕ) : IsOpen {z : Points n | valid L z} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  refine eventually_all.mpr fun i => ?_
  have h : Continuous (fun u : Points n => denom L (u i)) :=
    (continuous_apply 3).comp (L.toContinuousLinearMap.continuous.comp
      (continuous_embed.comp (continuous_apply i)))
  exact ((Complex.continuous_re.comp h).tendsto z).eventually (lt_mem_nhds (hz i))

lemma overlap_open (A : Motion) (n : ℕ) (δ : ℝ) : IsOpen (overlap A n δ) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  exact inter_mem ((core_open n δ).mem_nhds hz.1)
    (inter_mem ((valid_open _ _).mem_nhds hz.2.1)
      ((mapped_analytic hz.2.1).continuousAt.eventually ((core_open _ _).mem_nhds hz.2.2)))

private lemma seed_near (hd : 0 < δ) :
    ∀ᶠ A in 𝓝 (1:Motion), ∀ᶠ q : ℝ × ℝ in 𝓝 (1,1),
      timeStep q.1 ∈ Metric.ball pole δ ∧ 0 < (denom (extend A) (timeStep q.1)).re ∧
      act (extend A) (timeStep q.1) ∈ Metric.ball pole δ ∧
      secant (extend A) (timeStep q.1) (timeStep q.2) pole ∈ Metric.ball pole δ := by
  refine Filter.Eventually.curry (p := fun q : Motion × ℝ × ℝ =>
    timeStep q.2.1 ∈ Metric.ball pole δ ∧ 0 < (denom (extend q.1) (timeStep q.2.1)).re ∧
      act (extend q.1) (timeStep q.2.1) ∈ Metric.ball pole δ ∧
      secant (extend q.1) (timeStep q.2.1) (timeStep q.2.2) pole ∈ Metric.ball pole δ) ?_
  rw [← nhds_prod_eq]
  let p : Motion × ℝ × ℝ := (1,1,1)
  let a (q : Motion × ℝ × ℝ) := timeStep q.2.1
  let b (q : Motion × ℝ × ℝ) := timeStep q.2.2
  have ha : Continuous a := continuous_step.comp continuous_snd.fst
  have hb : Continuous b := continuous_step.comp continuous_snd.snd
  have h := joint_motion (continuousAt_fst (p := p))
  have h₁ : denom (extend p.1) (a p) ≠ 0 := by simp [p]
  have h₂ : denom (extend p.1) (b p) ≠ 0 := by simp [p]
  have h₀ := Metric.ball_mem_nhds pole hd
  have h₃ := h.image ha.continuousAt h₁
  have h₄ := h.diff ha hb (continuous_const (y := pole)) h₁ h₂
  exact ((ha.tendsto p).eventually h₀).and
    ((((Complex.continuous_re.tendsto _).comp (h.den ha.continuousAt).tendsto).eventually
      (lt_mem_nhds (by simp [p]))).and
      ((h₃.eventually (by simpa only [p,act_id] using! h₀)).and
        (h₄.eventually (by simpa only [p,secant_id] using! h₀))))

lemma reference_near (hd : 0 < δ) :
    ∀ᶠ A in 𝓝 (1:Motion), ∃ d > (0:ℝ), ∀ n, reference d n ∈ overlap A n δ := by
  filter_upwards [seed_near hd] with A h
  rw [nhds_prod_eq] at h
  obtain ⟨S,hS,T,hT,hst⟩ := eventually_prod_iff.mp h
  obtain ⟨b,hb,hB⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (inter_mem hS hT))
  let d := b-1
  have h₀ : 0 < d := sub_pos.mpr hb
  have hs {n} (i : Fin n) : S (seed d n i) ∧ T (seed d n i) := by
    have h' := seed_mem h₀ i
    rw [show 1+d = b by unfold d; ring] at h'
    exact hB h'
  refine ⟨d,h₀,fun n => ?_⟩
  have hp (i j : Fin n) := hst (hs i).1 (hs j).2
  have hV : valid (extend A) (reference d n) := fun i => (hp i i).2.1
  refine ⟨⟨?_,fun i => (hp i i).1⟩,hV,⟨?_,fun i => (hp i i).2.2.1⟩⟩
  · intro i j hij
    exact ⟨_,sub_pos.mpr (seed_mono h₀ hij),_,Metric.mem_ball_self hd,reference_diff ..⟩
  intro i j hij
  exact ⟨_,sub_pos.mpr (seed_mono h₀ hij),_,(hp i j).2.2.2,
    act_diff (pos_ne (hV i)) (pos_ne (hV j)) (reference_diff ..)⟩

lemma overlap_near (hd : 0 < δ) :
    ∀ᶠ A in 𝓝 (1:Motion), ∀ n, (overlap A n δ).Nonempty := by
  filter_upwards [reference_near hd] with A h
  obtain ⟨d,_,hd'⟩ := h
  exact fun n => ⟨_,hd' n⟩

end
end ConformalQFT.Spacetime.Projective
