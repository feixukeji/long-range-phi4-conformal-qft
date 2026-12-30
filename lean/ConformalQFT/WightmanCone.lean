import ConformalQFT.WightmanAxes

/-! The angular continuation applied to the actual Euclidean words.
Taking the direction of the momentum itself gives the joint cone bound.
The zero spatial momentum case is treated separately. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Wick
open Spectral
noncomputable section
set_option maxHeartbeats 1250000
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {hi : IsScaleInvariantField Δ ν} {hc : HasPointwiseCorrelations ν S}
    {hv : RealizesWords ν V} {χ : Waves V}

lemma energy_bound (hχ : χ ∈ good hi hc hv) (u : Direction) :
    0 ≤ energy (heat V) χ + component u.val χ := by
  choose Y hY hY' using rotation_extend hi hc hv u
  have h0 (w : Word) : supported timePlane.side (carry (rotation u 0) w.val) := by
    simpa using w.property
  have hh (i j : Word) :
      ∀ᶠ t : ℝ in 𝓝 0, ⟪Y i t,Y j (-t)⟫_ℂ = ⟪V i,V j⟫_ℂ := by
    have ht : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
    filter_upwards [hY' i, ht.eventually (hY' j),rotation_inside u i,
      ht.eventually (rotation_inside u j)] with t hi' hj' hit hjt
    rw [hi',← Complex.ofReal_neg,hj']
    simpa only [rotated_zero] using rotate_inner hi hv u i j
      (show t + -t = 0+0 by ring) hit hjt (h0 i) (h0 j)
  have ha (i j : Word) : ∀ᶠ t : ℝ in 𝓝 0, ⟪Y i t,V j⟫_ℂ = ⟪V i,Y j t⟫_ℂ := by
    filter_upwards [hY' i,hY' j,rotation_inside u i,rotation_inside u j] with t h₁ h₂ hit hjt
    rw [h₁,h₂]
    simpa only [rotated_zero] using rotate_inner hi hv u i j
      (show t + 0 = 0+t by ring) hit (h0 j) (h0 i) hjt
  refine energy_direction (shifts_abelian hi hv) (heat_law hi hc hv) hv.1 hY hh ha
    later ?_ ?_ hχ.1.1 (component_local hχ (dir_time u))
  · intro w
    rw [heat_val _ zero_le_one,one_smul,trans_apply hi hv (by simp)]
    exact (vec_word V (later w)).symm
  intro w
  filter_upwards [hY' (later w), hY' w, rotation_later hi hv u w,
    (Real.continuous_cos.tendsto 0).eventually (lt_mem_nhds (by simp : 0 < Real.cos 0))]
    with t h₁ h₂ h₃ ht
  rw [h₁,h₂,h₃]
  change _ = (heat V (Real.cos t)).val ((line V u.val (Real.sin t)).val (rotated V u w t))
  rw [heat_val _ ht.le,line_val V (dir_time u)]

def momentum (V : Word → H) (χ : Waves V) : R3 :=
  WithLp.toLp 2 ![energy (heat V) χ,-waveNum (line V e₁) χ,-waveNum (line V e₂) χ]

@[simp] lemma momentum_zero (χ : Waves V) : momentum V χ 0 = energy (heat V) χ := rfl
@[simp] lemma momentum_one (χ : Waves V) : momentum V χ 1 = -waveNum (line V e₁) χ := rfl
@[simp] lemma momentum_two (χ : Waves V) : momentum V χ 2 = -waveNum (line V e₂) χ := rfl

lemma pair_component (χ : Waves V) (x : R3) :
    pairing (momentum V χ) x = energy (heat V) χ * x 0 + component x χ := by
  rw [pairing,momentum_zero,momentum_one,momentum_two,component]
  ring

lemma norm_spatial (x : R3) (hx : x 0 = 0) : ‖x‖^2 = (x 1)^2+(x 2)^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp [hx]

lemma momentum_cone (hχ : χ ∈ good hi hc hv) : momentum V χ ∈ forward := by
  let p := momentum V χ
  let w := p - p 0 • e₀
  have hw : w 0 = 0 := by simp [w]
  have h₁ : w 1 = p 1 := by simp [w]
  have h₂ : w 2 = p 2 := by simp [w]
  have hp : 0 ≤ p 0 := energy_nonneg (heat_law hi hc hv) _
  have h : ‖w‖ ≤ p 0 := by
    by_cases h : w = 0
    · simpa [h]
    have hpos := norm_pos_iff.mpr h
    let u : Direction := ⟨‖w‖⁻¹ • w,by simp [hw],by
      rw [norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ hpos.ne']⟩
    have h' : 0 ≤ p 0 - p 1 * u.val 1 - p 2 * u.val 2 := by
      simp only [p,momentum_zero,momentum_one,momentum_two]
      have he := energy_bound hχ u
      unfold component at he
      linarith
    change 0 ≤ p 0 - p 1 * (‖w‖⁻¹*w 1) - p 2 * (‖w‖⁻¹*w 2) at h'
    have hn := norm_spatial w hw
    rw [h₁,h₂] at hn h'
    field_simp at h'
    apply (mul_le_mul_iff_left₀ hpos).mp
    linarith
  refine ⟨hp,?_⟩
  change p 1 ^ 2 + p 2 ^ 2 - p 0 ^ 2 ≤ 0
  rw [← h₁,← h₂,← norm_spatial w hw]
  exact sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) h 2)

end
end ConformalQFT.Spacetime.Wick
