import ConformalQFT.WightmanStrongLimit

/-! Positive-energy translation operators on the closed tube.
Bounded continuous momentum approximants give entire operator families,
contractive on the tube. Their strong limits agree with the original
Euclidean transfer operators on the Wick slice. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Wick
open Spectral
noncomputable section
set_option maxHeartbeats 1450000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Word → H} {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {hi : IsScaleInvariantField Δ ν} {hc : HasPointwiseCorrelations ν S}
    {hv : RealizesWords ν V} {z w : TubePoint}

def boundedCoord (V : Word → H) (n : ℕ) (i : Fin 3) : Operators V := by
  classical
  exact if h : ∃ A : Operators V, ∀ χ : Waves V, χ A = (finiteWave V n χ i : ℂ) then h.choose else 0

def approx (V : Word → H) (n : ℕ) (z : TubePoint) : Operators V :=
  NormedSpace.exp (Complex.I • (z 0 • boundedCoord V n 0 -
    z 1 • boundedCoord V n 1 - z 2 • boundedCoord V n 2))

lemma coord_eval (hs : Abelian (shifts V)) (n : ℕ) (i : Fin 3) (χ : Waves V) :
    χ (boundedCoord V n i) = (finiteWave V n χ i : ℂ) := by
  classical
  have h : ∃ A : Operators V, ∀ ψ : Waves V, ψ A = (finiteWave V n ψ i : ℂ) :=
    gelfand_onto hs ⟨_, Complex.continuous_ofReal.comp
      ((PiLp.continuous_apply 2 _ i).comp (finiteWave_cont V n))⟩
  rw [boundedCoord,dif_pos h]
  exact h.choose_spec _

lemma approx_eval (hs : Abelian (shifts V)) (n : ℕ) (z : TubePoint) (χ : Waves V) :
    χ (approx V n z) = phase (finiteWave V n χ) z := by
  rw [approx,eval_exp]
  simp only [map_smul,map_sub,smul_eq_mul,coord_eval hs,phase]
  ring_nf

lemma approx_norm (hs : Abelian (shifts V)) (n : ℕ) (hz : z ∈ closedUpper) :
    ‖(approx V n z).val‖ ≤ 1 := by
  refine norm_of_eval_le hs _ zero_le_one fun χ => ?_
  rw [approx_eval hs]
  exact phase_bound (project_mem ..) hz

lemma approx_analytic (V : Word → H) (n : ℕ) (z : TubePoint) : AnalyticAt ℂ (approx V n) z := by
  have h (i : Fin 3) : AnalyticAt ℂ (fun w : TubePoint => w i • boundedCoord V n i) z :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).analyticAt z).smul
      analyticAt_const
  exact (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp ((analyticAt_const (v := Complex.I)).smul
    (((h 0).sub (h 1)).sub (h 2)))

lemma approx_limit {χ : Waves V} (hχ : χ ∈ good hi hc hv) (z : TubePoint) :
    Tendsto (fun n => χ (approx V n z)) atTop (𝓝 (phase (momentum V χ) z)) := by
  simp_rw [approx_eval (shifts_abelian hi hv)]
  exact (continuous_phase z).continuousAt.tendsto.comp (finiteWave_limit hχ)

def evolve (V : Word → H) (z : TubePoint) : Op H := by
  classical
  exact if h : ∃ T : Op H, ‖T‖ ≤ 1 ∧
    ∀ v, Tendsto (fun n => (approx V n z).val v) atTop (𝓝 (T v)) then h.choose else 0

lemma evolve_norm (V : Word → H) (z : TubePoint) : ‖evolve V z‖ ≤ 1 := by
  unfold evolve
  split
  next h => exact h.choose_spec.1
  simp

lemma evolve_limit (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (hz : z ∈ closedUpper) (v : H) :
    Tendsto (fun n => (approx V n z).val v) atTop (𝓝 (evolve V z v)) := by
  classical
  have hs := shifts_abelian hi hv
  have h : ∃ T : Op H, ‖T‖ ≤ 1 ∧ ∀ v, Tendsto (fun n => (approx V n z).val v) atTop (𝓝 (T v)) := by
    refine strong_limit (A := fun n => approx V n z) (fun n => approx_norm hs n hz) fun x => ?_
    let _ : MeasurableSpace (Waves V) := borel _
    have hb : BorelSpace (Waves V) := ⟨rfl⟩
    obtain ⟨μ,hμ,hr⟩ := joint_measure hs x
    exact ⟨_,hb,μ,hμ,hr,(good_ae hr hi hc hv).mono fun _ hχ => ⟨_,approx_limit hχ z⟩⟩
  rw [evolve,dif_pos h]
  exact h.choose_spec.2 v

lemma euclid_eval {χ : Waves V} (hχ : χ ∈ good hi hc hv) {x : R3} (hx : 0 ≤ x 0) :
    χ (euclid V x) = phase (momentum V χ) (wick x) := by
  let y := x - x 0 • e₀
  have hy : y 0 = 0 := by simp [y]
  have h : euclid V x = heat V (x 0) * line V y 1 := by
    rw [heat,line,one_smul,← euclid_add hi hv (by simpa) hy.ge,add_sub_cancel]
  rw [h,map_mul,regularHeat_value (heat_law hi hc hv) hχ.1.1 hx,line_eval hχ hy,
    Complex.ofReal_exp,← Complex.exp_add,phase]
  simp only [wick, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    momentum_zero,momentum_one,momentum_two,component,y,PiLp.sub_apply,PiLp.smul_apply,
    smul_eq_mul,e₀_one,e₀_two,mul_zero,sub_zero,Complex.ofReal_neg,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_one]
  congr 1
  rw [show Matrix.vecHead (Matrix.vecTail ![(x 1:ℂ),(x 2:ℂ)]) = (x 2:ℂ) from rfl]
  linear_combination -(x 0 : ℂ) * (energy (heat V) χ : ℂ) * Complex.I_sq

lemma evolve_wick (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) {x : R3} (hx : 0 ≤ x 0) :
    evolve V (wick x) = transOp V x := by
  let _ : MeasurableSpace (Waves V) := borel _
  have : BorelSpace (Waves V) := ⟨rfl⟩
  have hs := shifts_abelian hi hv
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨μ,hμ,hr⟩ := joint_measure hs v
  have ht := tendsto_dist (l := atTop) (A := fun n => approx V n (wick x))
    (B := fun _ => euclid V x) hr (fun n => approx_norm hs n (wick_mem_closed hx))
    (fun _ => by rw [euclid_val V hx]; exact trans_norm ..)
  have h' : Tendsto (fun n => dist ((approx V n (wick x)).val v) ((euclid V x).val v))
      atTop (𝓝 0) := by
    apply ht
    filter_upwards [good_ae hr hi hc hv] with χ hχ
    rw [euclid_eval hχ hx]
    simpa only [sub_self] using (approx_limit hχ (wick x)).sub_const (phase (momentum V χ) (wick x))
  rw [euclid_val V hx] at h'
  exact tendsto_nhds_unique (evolve_limit hi hc hv (wick_mem_closed hx) v)
    (tendsto_iff_dist_tendsto_zero.mpr h')

lemma evolve_add (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (hz : z ∈ closedUpper) (hw : w ∈ closedUpper) :
    evolve V (z+w) = evolve V z * evolve V w := by
  have hs := shifts_abelian hi hv
  have he (n : ℕ) : approx V n (z+w) = approx V n z * approx V n w := by
    exact eval_ext hs fun χ => by simp only [map_mul,approx_eval hs,phase_add]
  refine ContinuousLinearMap.ext fun v =>
    tendsto_nhds_unique (evolve_limit hi hc hv (closedUpper_add hz hw) v) ?_
  simp_rw [he]
  exact op_limit_apply (A := fun n => (approx V n z).val) (a := evolve V z)
    (v := fun n => (approx V n w).val v) (w := evolve V w v) (evolve_limit hi hc hv hz)
    (Eventually.of_forall fun n => approx_norm hs n hz) (evolve_limit hi hc hv hw v)

end
end ConformalQFT.Spacetime.Wick
