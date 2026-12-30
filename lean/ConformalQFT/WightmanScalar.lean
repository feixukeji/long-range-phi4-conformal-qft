import ConformalQFT.WightmanPacketShift

/-! The scalar Wightman functions on the full tube, obtained by moving
all points into the vector tube by a common imaginary time translation. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1250000
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {n : ℕ} {z : Points n} {a b : TubePoint}

lemma tube_open (n : ℕ) : IsOpen (tube n) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  change ∀ᶠ y in 𝓝 z, ∀ i j, i < j → y j-y i ∈ upper
  simp only [eventually_all]
  intro i j hij
  exact (((continuous_apply j).sub (continuous_apply i)).tendsto z).eventually
    (upper_open.mem_nhds (hz i j hij))

lemma tube_offset (a : TubePoint) (hz : z ∈ tube n) : offset a z ∈ tube n := by
  intro i j hij
  rw [offset_diff]
  exact hz i j hij

lemma in_buffer : z ∈ buffer n 0 ↔ (∀ i, z i ∈ upper) ∧ z ∈ tube n := by
  simp only [buffer,tube,mem_ofPred,timeStep_zero,mul_zero,sub_zero,upper]

lemma ordered_tube {x : Sites n} : rotate x ∈ tube n ↔ ordered x := by
  change (∀ i j, i < j → wick (x j)-wick (x i) ∈ upper) ↔ _
  simp only [← wick_sub,wick_upper,PiLp.sub_apply,sub_pos,ordered,StrictMono]

lemma raise_time (a : TubePoint) : ∀ᶠ t in atTop, timeStep t+a ∈ upper := by
  filter_upwards [eventually_gt_atTop (spatial a-(a 0).im)] with t ht
  rw [upper_iff]
  have h : spatial (timeStep t+a) = spatial a := by simp [spatial,timeStep,wick]
  rw [h,Pi.add_apply,Complex.add_im,show (timeStep t 0).im = t by simp [timeStep,wick]]
  linarith

lemma raise_buffer (hz : z ∈ tube n) : ∀ᶠ t in atTop, offset (timeStep t) z ∈ buffer n 0 := by
  have h : ∀ᶠ t in atTop, ∀ i, timeStep t + z i ∈ upper :=
    eventually_all.mpr fun i => raise_time _
  exact h.mono fun t ht => in_buffer.mpr ⟨ht,tube_offset _ hz⟩

def liftTime (z : Points n) : ℝ := by
  classical
  exact if h : z ∈ tube n then (raise_buffer h).exists.choose else 0

def scalar (V : Word → H) (z : Points n) : ℂ :=
  ⟪V emptyWord,packet V (offset (timeStep (liftTime z)) z)⟫_ℂ

lemma empty_gram (S : Moments) (y : Sites n) : gramAt S (0 : Sites 0) y = (S n y : ℂ) := by
  have h {k m : ℕ} (he : k = m) (x : Sites m) : S k (x ∘ Fin.cast he) = S m x := by
    subst k; rfl
  rw [gramAt,KernelRP.glue,Fin.append_left_nil _ _ rfl,h]

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) (hd : Δ ≤ 1)
include hi hc hv he hd

lemma common_shift (ha : offset a z ∈ buffer n 0) (hb : offset b z ∈ buffer n 0) :
    ⟪V emptyWord,packet V (offset a z)⟫_ℂ = ⟪V emptyWord,packet V (offset b z)⟫_ℂ := by
  obtain ⟨t,h₁,h₂⟩ := ((raise_time (-a)).and (raise_time (-b))).exists
  have h {c : TubePoint} (h₀ : offset c z ∈ buffer n 0) (ht : timeStep t + -c ∈ upper) :
      ⟪V emptyWord,packet V (offset (timeStep t) z)⟫_ℂ =
        ⟪V emptyWord,packet V (offset c z)⟫_ℂ := by
    have hh := packet_shift hi hc hv he hd (upper_sub ht) h₀
    rw [offset_add,add_assoc,neg_add_cancel,add_zero] at hh
    rw [hh,vacuum_evolve hi hc hv (upper_sub ht)]
  exact (h ha h₁).symm.trans (h hb h₂)

lemma scalar_eq (ha : offset a z ∈ buffer n 0) :
    scalar V z = ⟪V emptyWord,packet V (offset a z)⟫_ℂ := by
  have hz : z ∈ tube n := by
    have h := tube_offset (-a) (in_buffer.mp ha).2
    rwa [offset_add,neg_add_cancel,offset_zero] at h
  refine common_shift hi hc hv he hd ?_ ha
  rw [liftTime,dif_pos hz]
  exact (raise_buffer hz).exists.choose_spec

lemma scalar_packet (hz : z ∈ buffer n 0) :
    scalar V z = ⟪V emptyWord,packet V z⟫_ℂ := by
  simpa only [offset_zero] using scalar_eq hi hc hv he hd (a := 0) (z := z) (by simpa)

lemma scalar_offset (a : TubePoint) (hz : z ∈ tube n) : scalar V (offset a z) = scalar V z := by
  obtain ⟨t,ht⟩ := (raise_buffer (tube_offset a hz)).exists
  rw [scalar_eq hi hc hv he hd ht,offset_add]
  rw [offset_add] at ht
  exact (scalar_eq hi hc hv he hd ht).symm

lemma scalar_analytic (n : ℕ) : AnalyticOnNhd ℂ (scalar V) (tube n) := by
  intro z hz
  obtain ⟨t,ht⟩ := (raise_buffer hz).exists
  have h := offset_analytic (timeStep t) z
  refine (((innerSL ℂ (V emptyWord)).analyticAt _).comp
    ((packet_analytic hi hc he hv hd n _ ht).comp h)).congr ?_
  filter_upwards [h.continuousAt.eventually ((buffer_open _ _).mem_nhds ht)] with w hw
  exact (scalar_eq hi hc hv he hd hw).symm

lemma scalar_wick (h1 : E1 S) {x : Sites n} (hx : ordered x) :
    scalar V (wick ∘ x) = (S n x : ℂ) := by
  obtain ⟨t,ht⟩ := (raise_buffer (ordered_tube.mpr hx)).exists
  let y (i : Fin n) := x i + t • e₀
  have hy : offset (timeStep t) (rotate x) = rotate y := by
    funext i
    simp [rotate,offset,y,wick_add,timeStep,add_comm]
  change scalar V (rotate x) = _
  rw [scalar_eq hi hc hv he hd ht,hy]
  rw [hy] at ht
  have h₀ : (0:Sites 0) ∈ euclideanBuffer 0 0 :=
    ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  rw [← packet_empty hi hc he hv (rotate (0:Sites 0)),
    packet_inner hi hc he hv h₀ (wick_buffer.mp ht),empty_gram]
  have hconf : x ∈ Conf (Fin n) R3 :=
    fun _ _ h => hx.injective (congrArg (fun u : R3 => u 0) h)
  exact congrArg Complex.ofReal (h1 n (LinearIsometryEquiv.refl ℝ R3) (t • e₀) x hconf)

end
end ConformalQFT.Spacetime.Wick
