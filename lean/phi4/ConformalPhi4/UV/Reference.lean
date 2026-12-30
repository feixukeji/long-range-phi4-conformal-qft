import ConformalPhi4.UV.Normalize
import ConformalPhi4.PremiseFourier
import ConformalPhi4.PremiseMollifier

/-! 从固定的非零参考核得到依赖 ε 的归一化参考核，
无须对整族核假设统一的定理 D 阈值。 -/
open MeasureTheory Set Filter Topology
open scoped SchwartzMap
namespace ConformalPhi4.Flow.FC.UV
noncomputable section
variable {t Δ : ℝ} {ν : Law} {L : ℕ} {D : DCutoff}

theorem amplify_scale (t : ℝ) (h : DScale Δ ν) : DScale Δ (amplify t ν) := by
  intro r hr n f g hg
  rw [amplitude_map,amplitude_map]
  apply h r hr
  intro i x
  change t * g i x = _ * (t * f i (r⁻¹ • x))
  rw [hg,mul_left_comm]

theorem amplify_ward (t : ℝ) (h : DExpWard Δ ν) : DExpWard Δ (amplify t ν) := by
  have hc (f : 𝓢(R3,ℝ)) (hf : HasCompactSupport f) : HasCompactSupport (t • f : 𝓢(R3,ℝ)) :=
    HasCompactSupport.smul_left (f := fun _ => t) hf
  have hm := (amplitude_meas t).aemeasurable (μ := ν)
  constructor
  · intro f hf
    refine (integrable_map_measure ((FieldBorel.cont_ev f).rexp.aestronglyMeasurable) hm).mpr ?_
    simpa only [Function.comp_def,amplitude_ev] using h.1 (t • f) (hc _ hf)
  · intro b f g hf hg
    have hw : Continuous fun φ : Field R3 => φ g * Real.exp (φ f) :=
      (FieldBorel.cont_ev g).mul (FieldBorel.cont_ev f).rexp
    rw [amplify,integral_map hm hw.aestronglyMeasurable]
    simp only [amplitude_ev]
    refine h.2 b _ _ (hc _ hf) fun x => ?_
    change t * g x = deltaStar Δ b (t • (f : R3 → ℝ)) x
    rw [hg,deltaStar,deltaStar,fderiv_const_smul f.differentiableAt]
    simp only [Pi.smul_apply,smul_apply,smul_eq_mul]
    ring

theorem Reference.normalized (h : Reference D L Δ ν) (hl : 0 < L) (ht : 0 < t) :
    Reference (bump D t ht) L Δ (amplify t ν) := by
  obtain ⟨hp,hs,hw,a,b,m,ha,hb,hi⟩ := h
  have ht4 : 0 < t^4 := by positivity
  refine ⟨Measure.isProbabilityMeasure_map (amplitude_meas t).aemeasurable,
    amplify_scale t hs,amplify_ward t hw,a/t^4,b/t^4,fun g => m (g*t^4)/t^2,
    div_pos ha ht4,(div_lt_div_iff_of_pos_right ht4).mpr hb,fun g hg => ?_⟩
  have hn : g*t^4 ∈ Ioo a b :=
    ⟨(div_lt_iff₀ ht4).mp hg.1,(lt_div_iff₀ ht4).mp hg.2⟩
  simpa only [mul_div_cancel_right₀ _ ht4.ne'] using bump_limit ht hl (hi _ hn)

def axis : R3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

def Normalized (D : DCutoff) (Δ : ℝ) :=
  ∃ G : 𝓢(R3,ℝ), (∀ x, D.g x = G x) ∧ noiseWeight G axis (3-2*Δ) = 1

theorem normalized_shape :
    ∃ (D : DCutoff) (t : ℝ → ℝ), (∃ x, D.g x ≠ 0) ∧
      (∀ x, 1/4 ≤ ‖x‖ → D.g x = 0) ∧
      ∃ lo > (0:ℝ), ∃ hi, ∀ ε ∈ Ioc (0:ℝ) (1/5),
        t ε ∈ Icc lo hi ∧ ∃ ht : 0 < t ε, Normalized (bump D (t ε) ht) ((3-ε)/4) := by
  classical
  obtain ⟨g,hs,hc,hr,he,hn,hg⟩ := exists_radial_noise_bump
  let D : DCutoff := ⟨g,hs,hn,fun A x => he _ _ (A.norm_map x),
    fun x hx => hr _ (by linarith)⟩
  let G := hc.toSchwartzMap hs
  obtain ⟨lo,hi,hl,h⟩ := exists_noise_amplitude G (show ‖axis‖ = 1 by simp [axis]) hg
  have he' (ε : ℝ) (hε : ε ∈ Ioc (0:ℝ) (1/5)) :
      3-2*((3-ε)/4) ∈ Icc (1:ℝ) 2 := by constructor <;> linarith [hε.1,hε.2]
  have hu ε hε := h _ (he' ε hε)
  let t ε := if hε : ε ∈ Ioc (0:ℝ) (1/5) then (hu ε hε).choose else 1
  refine ⟨D,t,?_,hr,lo,hl,hi,fun ε hε => ?_⟩
  · by_contra! hz
    change ∀ x, g x = 0 at hz
    simp [hz] at hg
  · have ht : t ε ∈ Icc lo hi ∧ noiseWeight (t ε • G) axis (3-2*((3-ε)/4)) = 1 := by
      unfold t; rw [dif_pos hε]; exact (hu ε hε).choose_spec
    exact ⟨ht.1,hl.trans_le ht.1.1,t ε • G,fun _ => rfl,ht.2⟩

theorem references_of_ward (h : TheoremDWardFamily) :
    ∃ (D : DCutoff) (t : ℝ → ℝ), (∃ x, D.g x ≠ 0) ∧
      (∀ x, 1/4 ≤ ‖x‖ → D.g x = 0) ∧
      ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
        ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ ht : 0 < t ε, Normalized (bump D (t ε) ht) ((3-ε)/4) ∧
          ∃ ν, Reference D L ((3-ε)/4) ν ∧
            Reference (bump D (t ε) ht) L ((3-ε)/4) (amplify (t ε) ν) := by
  obtain ⟨D,t,hD,hr,_,_,_,ht⟩ := normalized_shape
  obtain ⟨l,hl,h⟩ := h D
  refine ⟨D,t,hD,hr,l,hl,fun L hL ho => ?_⟩
  obtain ⟨e,he,hu⟩ := h L hL ho
  filter_upwards [Ioc_mem_nhdsGT he,Ioc_mem_nhdsGT (show (0:ℝ)<1/5 by norm_num)]
    with ε hε hε'
  obtain ⟨_,hp,hn⟩ := ht ε hε'
  obtain ⟨a,b,m,ν,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hu ε hε
  have hν : Reference D L ((3-ε)/4) ν := ⟨h₃,h₅,h₆,a,b,m,h₁,h₂,h₄⟩
  exact ⟨hp,hn,ν,hν,hν.normalized ho.pos hp⟩

end
end ConformalPhi4.Flow.FC.UV
