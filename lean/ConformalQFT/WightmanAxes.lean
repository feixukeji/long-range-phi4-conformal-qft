import ConformalQFT.WightmanRotateWord

/-! Jointly diagonalize positive-time and spatial translations. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Wick
open Spectral
noncomputable section
set_option maxHeartbeats 1300000
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}

def shifts (V : Word → H) := transOp V '' {a | 0 ≤ a 0}
abbrev Operators (V : Word → H) := ↥(bicomm (shifts V))
abbrev Waves (V : Word → H) := Characters (shifts V)

lemma shifts_abelian (hi : IsScaleInvariantField Δ ν) (hv : RealizesWords ν V) :
    Abelian (shifts V) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  change 0 ≤ x 0 at hx
  change 0 ≤ y 0 at hy
  have h {a : R3} (ha : 0 ≤ a 0) :
      transOp V a * transOp V y = transOp V y * transOp V a := by
    rw [← trans_add hi hv ha hy,← trans_add hi hv hy ha,add_comm]
  rw [trans_star hi hv hx]
  exact ⟨h hx,h (by simpa)⟩

def euclid (V : Word → H) (x : R3) : Operators V :=
  if hx : 0 ≤ x 0 then ⟨_,mem_of_mem (s := shifts V) ⟨x,hx,rfl⟩⟩ else 1

lemma euclid_val (V : Word → H) {x : R3} (h : 0 ≤ x 0) : (euclid V x).val = transOp V x := by
  rw [euclid,dif_pos h]

lemma euclid_zero (hi : IsScaleInvariantField Δ ν) (hv : RealizesWords ν V) : euclid V 0 = 1 :=
  Subtype.ext ((euclid_val V (by simp : 0 ≤ (0:R3) 0)).trans (trans_zero hi hv))

lemma euclid_add (hi : IsScaleInvariantField Δ ν) (hv : RealizesWords ν V)
    {x y : R3} (hx : 0 ≤ x 0) (hy : 0 ≤ y 0) :
    euclid V (x+y) = euclid V x * euclid V y := by
  apply Subtype.ext
  change (euclid V (x+y)).val = (euclid V x).val * (euclid V y).val
  rw [euclid_val V (show 0 ≤ (x+y) 0 from add_nonneg hx hy),euclid_val V hx,euclid_val V hy,
    trans_add hi hv hx hy]

def heat (V : Word → H) (t : ℝ) := euclid V (t • e₀)
def line (V : Word → H) (x : R3) (t : ℝ) := euclid V (t • x)

lemma heat_val (V : Word → H) {t : ℝ} (h : 0 ≤ t) :
    (heat V t).val = transOp V (t • e₀) := euclid_val V (by simpa)

lemma line_val (V : Word → H) {x : R3} (hx : x 0 = 0) (t : ℝ) :
    (line V x t).val = transOp V (t • x) := euclid_val V (by simp [hx])

lemma heat_law (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) : Heat (heat V) := by
  refine ⟨fun v => ?_,by simp [heat,euclid_zero hi hv],fun t ht u hu => ?_,fun t ht => ?_⟩
  · have h := trans_limit hi hc hv (a := fun t => t • e₀) (by fun_prop) 0
      (by simp) (l := 𝓝[>] 0) nhdsWithin_le_nhds (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using (show 0 < t from ht).le) v
    rw [zero_smul,trans_zero hi hv] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [heat_val _ (show 0 < t from ht).le]
  · rw [heat,add_smul]
    exact euclid_add hi hv (by simpa) (by simpa)
  · have hp : 0 ≤ (t • e₀) 0 := by simpa
    refine ⟨Subtype.ext ?_,by rw [heat_val _ ht]; exact trans_norm ..⟩
    change star (heat V t).val = (heat V t).val
    rw [heat_val _ ht,trans_star hi hv hp,flip_smul,flip_e₀,smul_neg,neg_neg]

lemma line_law (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) {x : R3} (hx : x 0 = 0) : StrongLine (line V x) := by
  refine ⟨fun v => continuous_iff_continuousAt.mpr fun t => ?_,
    by simp [line,euclid_zero hi hv],fun t u => ?_,fun t => ?_⟩
  · simp only [line_val V hx]
    exact trans_limit hi hc hv (a := fun t => t • x) (by fun_prop) t
      (by simp [hx]) le_rfl (Eventually.of_forall fun _ => by simp [hx]) v
  · rw [line,add_smul]
    exact euclid_add hi hv (by simp [hx]) (by simp [hx])
  rw [line_val V hx]
  exact trans_norm ..

def e₁ : R3 := EuclideanSpace.single 1 1
def e₂ : R3 := EuclideanSpace.single 2 1
@[simp] lemma e₁_time : e₁ 0 = 0 := by simp [e₁]
@[simp] lemma e₂_time : e₂ 0 = 0 := by simp [e₂]

lemma spatial_basis {x : R3} (hx : x 0 = 0) : x = x 1 • e₁ + x 2 • e₂ := by
  ext i
  fin_cases i <;> simp [e₁,e₂,hx]

def good (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) : Set (Waves V) :=
  regularHeat (heat V) ∩ regularLine (line_law hi hc hv e₁_time) ∩
    regularLine (line_law hi hc hv e₂_time)

lemma good_open (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) : IsOpen (good hi hc hv) :=
  ((regularHeat_open _).inter (regularLine_open _)).inter (regularLine_open _)

lemma good_ae [MeasurableSpace (Waves V)] [BorelSpace (Waves V)] {v : H} {μ : Measure (Waves V)}
    [IsFiniteMeasure μ] (hμ : Rep (shifts V) v μ)
    (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) : ∀ᵐ χ ∂μ, χ ∈ good hi hc hv :=
  ((regularHeat_ae hμ (heat_law hi hc hv)).and
    (regularLine_ae hμ (line_law hi hc hv e₁_time))).and
    (regularLine_ae hμ (line_law hi hc hv e₂_time))

def component (x : R3) (χ : Waves V) : ℝ :=
  waveNum (line V e₁) χ * x 1 + waveNum (line V e₂) χ * x 2

variable {hi : IsScaleInvariantField Δ ν} {hc : HasPointwiseCorrelations ν S}
    {hv : RealizesWords ν V} {χ : Waves V}

lemma line_eval (hχ : χ ∈ good hi hc hv) {x : R3} (hx : x 0 = 0) (t : ℝ) :
    χ (line V x t) = Complex.exp ((component x χ * t : ℝ) * (Complex.I : ℂ)) := by
  have he : line V x t = line V e₁ (t*x 1) * line V e₂ (t*x 2) := by
    unfold line
    rw [← euclid_add hi hv (by simp) (by simp),← smul_smul,← smul_smul,← smul_add,← spatial_basis hx]
  rw [he,map_mul,regularLine_value _ hχ.1.2,regularLine_value _ hχ.2,← Complex.exp_add]
  unfold component waveNum
  push_cast
  ring_nf

lemma component_local (hχ : χ ∈ good hi hc hv) {x : R3} (hx : x 0 = 0) :
    LocalFrequency (line V x) (component x) χ := by
  filter_upwards [(good_open hi hc hv).mem_nhds hχ] with ψ hψ
  exact ⟨((continuous_frequency _ hψ.1.2).mul continuousAt_const).add
    ((continuous_frequency _ hψ.2).mul continuousAt_const),line_eval hψ hx⟩

end
end ConformalQFT.Spacetime.Wick
