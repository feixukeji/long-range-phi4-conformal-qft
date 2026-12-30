import ConformalPhi4.TheoremDCutoff
import ConformalPhi4.CutMeas

/-! §2.3. The Gibbs tilt and rescaled random tempered distribution on a finite torus. -/

open MeasureTheory TopologicalSpace Set
open scoped SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section

variable {a Δ g m : ℝ} {D : DCutoff} {γ : Measure Sm}

theorem eval_cont (φ : Sm) : Continuous (eval φ) :=
  (sm_cont φ).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous

theorem eval_joint : Measurable (fun z : Sm × R3 => eval z.1 z.2) :=
  joint_meas.comp (measurable_fst.prodMk
    ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.measurable.comp measurable_snd))

def periodicSet (a : ℝ) : Set Sm := {φ | ∀ x z, eval φ (x + shift a z) = eval φ x}

lemma measurable_periodicSet (a : ℝ) : MeasurableSet (periodicSet a) := by
  have he : periodicSet a = ⋂ z : Fin 3 → ℤ, ⋂ n : ℕ,
      {φ | eval φ (denseSeq R3 n + shift a z) = eval φ (denseSeq R3 n)} := by
    ext φ
    simp only [periodicSet,mem_ofPred,mem_iInter]
    refine ⟨fun h z n => h _ _,fun h x z => ?_⟩
    have hf : (fun u => eval φ (u + shift a z)) = eval φ :=
      (denseRange_denseSeq R3).equalizer ((eval_cont φ).comp
        (continuous_id.add continuous_const)) (eval_cont φ) (funext (h z))
    exact congrFun hf x
  rw [he]
  exact MeasurableSet.iInter fun z => MeasurableSet.iInter fun n =>
    measurableSet_eq_fun (ev_meas_at _) (ev_meas_at _)

theorem periodic_bound (ha : 0 < a) {φ : Sm} (hφ : φ ∈ periodicSet a) :
    ∃ C ≥ 0, ∀ x, |eval φ x| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:E3)) (b := fun _ => a)).exists_bound_of_continuousOn
    (sm_cont φ).continuousOn
  refine ⟨C,(norm_nonneg _).trans (hC 0 ⟨le_rfl, fun _ => ha.le⟩),fun x => ?_⟩
  let z := fun i => -⌊x i / a⌋
  rw [← hφ x z,← Real.norm_eq_abs]
  apply hC
  constructor
  · intro i
    change 0 ≤ x i + a * ((-⌊x i / a⌋ : ℤ) : ℝ)
    push_cast
    linarith [(le_div_iff₀ ha).mp (Int.floor_le (x i / a))]
  · intro i
    change x i + a * ((-⌊x i / a⌋ : ℤ) : ℝ) ≤ a
    push_cast
    linarith [(div_lt_iff₀ ha).mp (Int.lt_floor_add_one (x i / a))]

/-- Use zero off the measurable set of periodic paths. -/
def rescaled (ha : 0 < a) (Λ Δ : ℝ) (φ : Sm) : Field R3 := by
  classical
  exact if hp : φ ∈ periodicSet a then
    Smear.ofFun (fun x => Λ^Δ * eval φ (Λ • x))
      (continuous_const.mul ((eval_cont φ).comp (continuous_const_smul Λ))) (by
        obtain ⟨C,hC,hb⟩ := periodic_bound ha hp
        refine ⟨0,|Λ^Δ| * C,by positivity,fun x => ?_⟩
        rw [pow_zero,mul_one,abs_mul]
        exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _))
  else 0

lemma rescaled_apply (ha : 0 < a) (Λ Δ : ℝ) {φ : Sm} (hp : φ ∈ periodicSet a)
    (f : 𝓢(R3,ℝ)) :
    rescaled ha Λ Δ φ f = ∫ x, Λ^Δ * eval φ (Λ • x) * f x := by
  rw [rescaled,dif_pos hp]; rfl

theorem measurable_rescaled (ha : 0 < a) (Λ Δ : ℝ) : Measurable (rescaled ha Λ Δ) := by
  apply Smear.meas_Field
  intro f
  let u := fun φ : Sm => ∫ x, Λ^Δ * eval φ (Λ • x) * f x
  have he : (fun φ => rescaled ha Λ Δ φ f) = (periodicSet a).indicator u := by
    funext φ
    by_cases hp : φ ∈ periodicSet a
    · rw [indicator_of_mem hp]; exact rescaled_apply ha Λ Δ hp f
    · rw [indicator_of_notMem hp,rescaled,dif_neg hp]; rfl
  rw [he]
  refine Measurable.indicator ?_ (measurable_periodicSet a)
  have hm : Measurable (fun z : Sm × R3 => Λ^Δ * eval z.1 (Λ • z.2) * f z.2) :=
    (measurable_const.mul (eval_joint.comp
      (measurable_fst.prodMk ((continuous_const_smul Λ).measurable.comp measurable_snd)))).mul
        (f.continuous.measurable.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_V (D : DCutoff) (Δ g m a : ℝ) : Measurable (D.V Δ g m a) := by
  let c := D.P Δ 0 1 0
  have hm : Measurable (fun z : Sm × R3 =>
      g * wick4 c (eval z.1 z.2) + m * wick2 c (eval z.1 z.2)) := by
    have he := eval_joint
    unfold wick4 wick2
    exact ((((he.pow_const 4).sub ((he.pow_const 2).const_mul _)).add_const _).const_mul _).add
      (((he.pow_const 2).sub_const _).const_mul _)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (cell a))).measurable

theorem integrable_density (D : DCutoff) [IsFiniteMeasure γ] (hg : 0 < g) (Δ m a : ℝ) :
    Integrable (fun φ => Real.exp (-D.V Δ g m a φ)) γ := by
  let c := D.P Δ 0 1 0
  let B := (|m| + 6*g*|c|)^2/(4*g) + 3*g*c^2 + |m| * |c|
  have hc : ∀ u : R3 → ℝ, Continuous u → IntegrableOn u (cell a) := by
    intro u hu
    let s := Icc (fun _ : Fin 3 => -(a/2)) (fun _ => a/2)
    have hs : IsCompact s := isCompact_Icc
    have ht := hs.image (PiLp.continuous_toLp 2 _)
    refine (hu.continuousOn.integrableOn_compact ht).mono_set ?_
    intro x hx
    exact ⟨WithLp.ofLp x,⟨fun i => (hx i).1, fun i => (hx i).2.le⟩,rfl⟩
  refine Integrable.of_bound ((D.measurable_V Δ g m a).neg.exp).aestronglyMeasurable
    (Real.exp (-(∫ _ in cell a, -B))) (ae_of_all _ fun φ => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp,neg_le_neg_iff]
  refine integral_mono (hc _ continuous_const) (hc _ ?_) (fun x => CutMeas.pot_lo hg m c _)
  have he := eval_cont φ
  unfold wick4 wick2
  fun_prop

theorem Gaussian.exists_cut {L N k q : ℕ} (hγ : D.Gaussian Δ L (N+k) q γ)
    (hL : 0 < L) (hg : 0 < g) (m : ℝ) : ∃ ν, D.IsCut Δ g m L N k q ν := by
  have := hγ.1
  have ha : 0 < side L (N+k) q := by unfold side; positivity
  have hi := D.integrable_density (γ := γ) hg Δ m (side L (N+k) q)
  have hp : IsProbabilityMeasure (γ.tilted (fun φ => -D.V Δ g m (side L (N+k) q) φ)) :=
    isProbabilityMeasure_tilted hi
  have hm := measurable_rescaled ha ((L:ℝ)^N) Δ
  refine ⟨_,γ,_,hγ,hm,?_,hi,Measure.isProbabilityMeasure_map hm.aemeasurable,rfl⟩
  exact hγ.2.2.2.2.mono fun _ hφ => rescaled_apply ha _ _ hφ

end
end ConformalPhi4.Flow.FC.DCutoff
