import ConformalQFT.ShellData
import ConformalQFT.ShellDrift

/-! The difference of the two normalized low frequency covariances is
smooth and supported in the unit ball. Control its derivatives and their
integrals uniformly before choosing the scale factor. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Shell Mesh DCutoff
open scoped SchwartzMap Real FourierTransform ContDiff
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5900
set_option Elab.async false

def cross (F : ℝ → ℝ) (D : DCutoff) (ε : ℝ) (L : ℕ) (x : R3) :=
  low F (power ε) x - (L:ℝ)^(-(2*dim ε))*D.P (dim ε) 0 1 ((L:ℝ)⁻¹ • x)

def cost (F : 𝓢(ℝ,ℝ)) (D : DCutoff) (T : ℝ) (a : MultiIndex) :=
  Band.J F a + T^2 * D.supD (wd a)

lemma cost_pos (F : 𝓢(ℝ,ℝ)) (D : DCutoff) (T : ℝ) (a : MultiIndex) :
    0 < cost F D T a :=
  add_pos_of_pos_of_nonneg (low_derivatives F _).choose_spec.1
    (mul_nonneg (sq_nonneg _) (D.supD_nonneg _))

def room := volume.real (Metric.closedBall (0:E3) 1)

lemma room_nn : 0 ≤ room := measureReal_nonneg

lemma compact_bound {f : Sm} {C : ℝ} (a : MultiIndex)
    (h : ∀ x, 1 < euclideanLength x → (f:E3 → ℝ) x = 0)
    (hb : ∀ x, |(pa a f:E3 → ℝ) x| ≤ C) :
    (∫ x, |(pa a f:E3 → ℝ) x|) ≤ room*C := by
  have he (x : E3) (hx : x ∉ Metric.closedBall (0:E3) 1) : (pa a f:E3 → ℝ) x = 0 := by
    rw [mem_closedBall_zero_iff,not_le] at hx
    have ho : IsOpen {x | 1 < euclideanLength x} :=
      isOpen_lt continuous_const (DCutoff.euclid.continuous.norm)
    exact pa_loc ho a (fun y hy => h _ hy) _ (hx.trans_le (toLp_ge x))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall (0:E3) 1)
    (f := fun x => |(pa a f:E3 → ℝ) x|) (fun x hx => by rw [he x hx,abs_zero]) |>.symm]
  refine (setIntegral_mono_on ((sm_cont (pa a f)).abs.continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)) (integrableOn_const (measure_closedBall_lt_top.ne))
    measurableSet_closedBall (fun x _ => hb x)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul]; rfl

variable {F : 𝓢(ℝ,ℝ)} {D : DCutoff} {ε t T : ℝ} {u : 𝓢(R3,ℝ)}
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (he : ε ∈ Ioc (0:ℝ) (1/5))
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (profile F (power ε) ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0)

lemma exponent (ε : ℝ) : 3-2*power ε = 2*dim ε := by unfold power dim; ring

include he hn hu hz in
lemma same_exterior (hd : UV.Normalized D (dim ε)) (x : R3) (hx : 1 < ‖x‖) :
    low F (power ε) x = D.P (dim ε) 0 1 x := by
  have hp := power_interval he
  rw [low_eq ⟨hp.1.le,hp.2⟩ hu,DCutoff.P,← exponent]
  exact match_reference hp hn hu hz (by rw [exponent,mul_div_cancel_left₀ _ (by norm_num)]; exact hd) hx

include he in
lemma kernel_bound (F : 𝓢(ℝ,ℝ)) {f : Sm}
    (hf : (f:E3 → ℝ) = low F (power ε) ∘ euclid) (a : MultiIndex) (x : E3) :
    |(pa a f:E3 → ℝ) x| ≤ Band.J F a := by
  have hs := power_interval he
  have h : f = Band.field (limit_smooth F ⟨hs.1.le,hs.2⟩ (Subset.refl (Ioi 1))) :=
    Subtype.ext hf
  rw [h,Band.derivative]
  exact (Band.axis_bound _ _ _).trans ((low_derivatives F _).choose_spec.2 _
    ⟨hs.1.le,hs.2⟩ _)

include he in
lemma reference_bound (ht : 0 < t) (hT : t ≤ T) {f : Sm}
    (hf : (f:E3 → ℝ) = fun x => (UV.bump D t ht).P (dim ε) 0 1 (euclid x))
    (a : MultiIndex) (x : E3) :
    |(pa a f:E3 → ℝ) x| ≤ T^2 * D.supD (wd a) := by
  have hp : 1 ≤ 2*dim ε := by unfold dim; linarith [he.2]
  have h : f = t^2 • D.shellIntegral hp (s := 0) le_rfl := by
    apply Subtype.ext
    funext y
    rw [hf]
    dsimp only
    rw [UV.bump_P]
    exact congrArg (t^2 * ·) (D.shell_value hp le_rfl zero_le_one y).symm
  rw [h,map_smul,pa_wd]
  change |t^2 * _| ≤ _
  rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
  exact mul_le_mul (pow_le_pow_left₀ ht.le hT _) (D.shell_bound hp le_rfl zero_le_one _ _)
    (abs_nonneg _) (sq_nonneg _)

include he hn hu hz in
theorem difference (ht : 0 < t) (hT : t ≤ T) (hd : UV.Normalized (UV.bump D t ht) (dim ε))
    {f g : Sm} (hf : (f:E3 → ℝ) = low F (power ε) ∘ euclid)
    (hg : (g:E3 → ℝ) = fun x => (UV.bump D t ht).P (dim ε) 0 1 (euclid x)) :
    let v := f-g
    (∀ x, 1 < euclideanLength x → (v:E3 → ℝ) x = 0) ∧
    ∀ a : MultiIndex, (∀ x, |(pa a v:E3 → ℝ) x| ≤ cost F D T a) ∧
      (∫ x, |(pa a v:E3 → ℝ) x|) ≤ room * cost F D T a := by
  intro v
  have hoff (x) (hx : 1 < euclideanLength x) : (v:E3 → ℝ) x = 0 := by
    change (f:E3 → ℝ) x - (g:E3 → ℝ) x = 0
    rw [hf,hg,sub_eq_zero]
    exact same_exterior hn he hu hz hd _ hx
  refine ⟨hoff,fun a => ?_⟩
  have hb (x) : |(pa a v:E3 → ℝ) x| ≤ cost F D T a := by
    unfold v
    rw [map_sub]
    exact (abs_sub _ _).trans (add_le_add (kernel_bound he F hf a x)
      (reference_bound he ht hT hg a x))
  exact ⟨hb,compact_bound a hoff hb⟩

end
end ConformalQFT.Lattice.Bridge
