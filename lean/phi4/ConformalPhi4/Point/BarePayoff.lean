import ConformalPhi4.Point.InitialGas

/-! 初始分量的归一化多标记读数恰为去体积前的实际期望。 -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Classical Polymer Limit
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {ι : Type} [DecidableEq ι] {s : Finset ι}
  {F : Dynamics.Frame A g m C B} {U : PairPlan P} {ν : Law}
  {b : ι → Blk} {V : ι → Finset Blk} {u : ι → Family A}
  (hu : ∀ i ∈ s, PinnedAt A (b i) (V i) (u i))
  (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Apart (Tch P.L) (V i) (V j))

def initialRead (A : D.Dynamics P ε) (g m : ℝ) (b : ι → Blk) (u : ι → Family A)
    (s : Finset ι) (q k : ℕ) :=
  manyPayoff A g m q k 0 (starts A b u (sideAt P.L q k)) s

lemma projected_period (P : Plan N) (k : ℕ) :
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧ ∀ q, sideAt P.L q k = R q + 3 := by
  refine ⟨fun q => sideAt P.L q k - 3,?_,?_⟩
  · exact tendsto_atTop_mono (fun q => by have := sideAt_ge P.odd.pos q k; dsimp; omega) tendsto_id
  intro q
  have := sideAt_ge P.odd.pos q k
  dsimp only
  omega

include hu ha in
lemma initial_identity (g m : ℝ) (k : ℕ) {p : Sm → ℝ}
    (hp : ∀ φ, ∏ i ∈ s, observable A g m (V i) (values (u i)) φ = (p φ:ℂ)) :
    ∀ᶠ q in atTop, ∀ φ ∈ periodicSet (DCutoff.side P.L k q),
      densityMany (sideAt P.L q k) A g m 0 (starts A b u (sideAt P.L q k)) s φ =
      ((Real.exp (-D.V (scalingDimension ε) g m (DCutoff.side P.L k q) φ) * p φ : ℝ):ℂ) := by
  obtain ⟨R,hR,h⟩ := projected_period P k
  filter_upwards [hR.eventually (densityMany_bare hu ha g m)] with q hq φ hφ
  rw [← sideAt_real] at hφ ⊢
  let Q := sideAt P.L q k
  have he (a : ℕ) [NeZero a] (ha : a = R q+3) (hφ : φ ∈ periodicSet a) :
      densityMany a A g m 0 (starts A b u a) s φ =
      ((Real.exp (-D.V (scalingDimension ε) g m a φ) * p φ : ℝ):ℂ) := by
    subst a
    rw [hq φ hφ,hp,bulkF_zero,mul_comm,Complex.ofReal_mul]
  exact he Q (h q) hφ

include hu ha in
theorem initial_sample (d : WardCase F U ν) (k l : ℕ) {p : Sm → ℝ}
    (hp : ∀ φ, ∏ i ∈ s, observable A g m (V i) (values (u i)) φ = (p φ:ℂ))
    (hi : ∀ q, Integrable (fun φ => weightAt D (scalingDimension ε) g m P.L k l 0 q φ *
      p φ) (d.data.gaussian k l q)) :
    ∀ᶠ q in atTop, initialRead A g m b u s q (k+l) =
      (sample (d.data.gaussian k l) (weightAt D (scalingDimension ε) g m P.L k l 0) p q : ℂ) := by
  obtain ⟨room,_,he,_⟩ := d.ready
  filter_upwards [initial_identity hu ha g m (k+l) hp,eventually_ge_atTop 26] with q hq hq'
  have law := d.data.law k l q
  have := law.1
  let W := weightAt D (scalingDimension ε) g m P.L k l 0 q
  let γ := d.data.gaussian k l q
  let a := sideAt P.L q (k+l)
  let Z := densityMany a A g m 0 (starts A b u a) s
  let D₀ := density₀ a A g m 0
  have h₁ : (fun φ => ((W φ * p φ:ℝ):ℂ)) =ᵐ[γ] Z := law.2.2.2.2.mono fun φ hφ => by
    dsimp only [W]
    rw [weightAt_zero]
    exact (hq φ hφ).symm
  have h₂ : (fun φ => (W φ:ℂ)) =ᵐ[γ] D₀ := by
    filter_upwards with φ
    rw [show D₀ φ = bulkF A g m 0 a φ from rfl,bulkF_zero,
      show (a:ℝ) = DCutoff.side P.L (k+l) q from sideAt_real ..]
    exact congrArg Complex.ofReal (weightAt_zero ..)
  have hw : Integrable W γ := weight_int (f := 0) P.odd.pos d.positive law HasCompactSupport.zero m
  have hn := integrate_all P.odd.pos (dim_lower A) (shells_spec A q) _ law
    ((hi q).ofReal.congr h₁)
  have hd := integrate_all P.odd.pos (dim_lower A) (shells_spec A q) _ law (hw.ofReal.congr h₂)
  have hz := (route₀ F.critical (by omega : 29 ≤ q+3) room.triple he 0 (k+l)).value
  change run A q (k+l) Z / vacAll A g m q 0 (k+l) = ((avg γ W p):ℂ)
  rw [← hz]
  change descend _ _ _ _ _ / descend _ _ _ _ _ = _
  rw [← hn,← hd,← integral_congr_ae h₁,← integral_congr_ae h₂,
    integral_complex_ofReal,integral_complex_ofReal,avg,Complex.ofReal_div]

include hu ha in
theorem initial_product (d : WardCase F U ν) (k l : ℕ) {n : ℕ} (x : Fin n → E3)
    (hp : ∀ φ, ∏ i ∈ s, observable A g m (V i) (values (u i)) φ = (Limit.productAt x φ:ℂ)) :
    Tendsto (fun q => initialRead A g m b u s q (k+l)) atTop
      (𝓝 (rawMoment d.data k l x : ℂ)) := by
  refine ((Complex.continuous_ofReal.tendsto _).comp (product_volume d k l x)).congr'
    ((initial_sample hu ha d k l hp ?_).mono (fun _ h => h.symm))
  intro q
  have := (d.data.law k l q).1
  obtain ⟨_,_,hG⟩ := gaussian_GF P.odd.pos (dim_lower A) (d.data.law k l q)
  exact product_int (weight_um (f := 0) P.odd.pos d.positive (d.data.law k l q) hG
    HasCompactSupport.zero m) hG.um x

end
end ConformalPhi4.Volume
