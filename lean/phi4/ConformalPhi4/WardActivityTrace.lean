import ConformalPhi4.WardActivityPull
import ConformalPhi4.BMSLocalSmooth

/-! §3.1. Functions of the traces through order two have all the sharp continuity properties. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Classical

variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
local notation "V" => Field σ hσ X

theorem Regular.of_comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : V →L[ℝ] F) (ht : ∀ v, ‖T v‖ ≤ directionNorm σ hσ X v)
    {f : F → ℂ} (hf : ContDiff ℝ 9 f) : Regular (f ∘ T) := by
  let p := directionNorm σ hσ X
  have h (j : ℕ) (A : F [×j]→L[ℝ] ℂ) (u : Fin j → Dir p) :
      ‖A (fun i => T (u i).val)‖ ≤ ‖A‖ :=
    (A.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => (ht _).trans (u i).property)))
  refine ⟨UniformJets.activity ⟨fun _ => hf.comp T.contDiff,fun j hj => ?_⟩,rfl⟩
  have he (u : Unit × (Fin j → Dir p)) (x) :
      tested p j (fun _ : Unit => f ∘ T) u x =
        iteratedFDeriv ℝ j f (T x) (fun i => T (u.2 i).val) := by
    unfold tested
    rw [T.iteratedFDeriv_comp_right hf _ (by exact_mod_cast hj)]; rfl
  refine ⟨fun x => ⟨‖iteratedFDeriv ℝ j f (T x)‖,norm_nonneg _,fun u => ?_⟩,fun x ε hε => ?_⟩
  · rw [he]; exact h _ _ _
  · have hc := (contDiff_nat_iff_continuous_differentiable.mp hf).1 j hj
    filter_upwards [((hc.comp T.continuous).tendsto x).eventually
      (Metric.ball_mem_nhds _ hε)] with y hy u
    rw [he,he]
    rw [dist_eq_norm] at hy
    exact (h _ (iteratedFDeriv ℝ j f (T y) - iteratedFDeriv ℝ j f (T x)) u.2).trans hy.le

abbrev TraceSpace (X : Finset Blk) :=
  ∀ x : X, {a // a ∈ mi 2} → C(↥(cube x.val.pos), ℝ)

def traces (σ : ℕ) (hσ : 2 ≤ σ) (X : Finset Blk) : Field σ hσ X →ₗ[ℝ] TraceSpace X where
  toFun v x a := traceL x a v
  map_add' v w := by funext x a; exact map_add (traceL x a) v w
  map_smul' c v := by funext x a; exact map_smul (traceL x a) c v

lemma norm_traces (v : V) : ‖traces σ hσ X v‖ ≤ directionNorm σ hσ X v := by
  refine (pi_norm_le_iff_of_nonneg (apply_nonneg _ _)).mpr fun x =>
    (pi_norm_le_iff_of_nonneg (apply_nonneg _ _)).mpr fun a => ?_
  exact (ContinuousMap.norm_le _ (apply_nonneg _ _)).mpr fun y =>
    trace_le_direction v x a y.property

theorem TraceBound.of_traces (B : TraceBound σ hσ X)
    {f : TraceSpace X → ℂ} (hf : ContDiff ℝ 9 f) : Regular (fun v : V => f (traces σ hσ X v)) := by
  obtain ⟨C,_,hc⟩ := B
  exact Regular.of_comp ((traces σ hσ X).mkContinuous C fun v => (norm_traces v).trans (hc v))
    norm_traces hf

def readTrace (w : TraceSpace X) (x : X) (a : {a // a ∈ mi 2}) (y : E3) : ℝ :=
  if hy : y ∈ cube x.val.pos then w x a ⟨y,hy⟩ else 0

lemma read_traces (v : V) (x : X) (a : {a // a ∈ mi 2}) {y : E3} (hy : y ∈ cube x.val.pos) :
    readTrace (traces σ hσ X v) x a y = fieldTrace v x a y := by
  rw [readTrace,dif_pos hy]; rfl

lemma trace_smooth {l : Blk} (x : X) (a : {a // a ∈ mi 2}) (u : E3 → E3) (hu : Continuous u)
    (he : ∀ y ∈ cb l, u y ∈ cube x.val.pos) :
    SmoothBounded (volume.restrict (cb l))
      (fun w : TraceSpace X => fun y => (readTrace w x a (u y) : ℂ)) := by
  apply SmoothBounded.linear (C := 1) zero_le_one
  · intro w
    have hc : ContinuousOn (readTrace w x a) (cube x.val.pos) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (w x a).continuous.congr fun y => by
        simp [readTrace,y.property]
    exact (Complex.continuous_ofReal.comp_continuousOn
      (hc.comp hu.continuousOn he)).aestronglyMeasurable (cb_meas l)
  · intro v w
    filter_upwards [ae_restrict_mem (cb_meas l)] with y hy
    simp [readTrace,he y hy]
  · intro c v
    filter_upwards [ae_restrict_mem (cb_meas l)] with y hy
    simp [readTrace,he y hy,Complex.real_smul]
  · intro v
    filter_upwards [ae_restrict_mem (cb_meas l)] with y hy
    rw [Complex.norm_real,readTrace,dif_pos (he y hy),one_mul]
    exact (ContinuousMap.norm_coe_le_norm _ _).trans
      ((norm_le_pi_norm (v x) a).trans (norm_le_pi_norm v x))

theorem TraceBound.potential_regular (B : TraceBound σ hσ X)
    {Y : Set E3} (hy : MeasurableSet Y) (g m : ℂ) (c : ℝ) :
    Regular (potential (hσ := hσ) (X := X) Y g m c) := by
  let W := fun t : ℝ => g * (wick4 c t : ℂ) + m * (wick2 c t : ℂ)
  let f := fun w : TraceSpace X => ∑ x : X, ∫ y in cb x.val,
    Y.indicator (fun _ => (1:ℂ)) y * W (readTrace w x (zeroIndex 2) y)
  have he : potential (hσ := hσ) (X := X) Y g m c = fun φ => f (traces σ hσ X φ) := by
    funext φ
    unfold potential f
    refine sum_congr rfl fun x _ => ?_
    rw [← Measure.restrict_restrict hy,← integral_indicator hy]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (cb_meas x.val)] with y hy'
    by_cases h : y ∈ Y
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h,one_mul,read_traces _ _ _ (cb_sub_cube hy')]
    · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,zero_mul]
  rw [he]
  apply B.of_traces
  refine ContDiff.sum fun x _ => ?_
  have ht := trace_smooth (l := x.val) x (zeroIndex 2) id continuous_id (fun _ hy => cb_sub_cube hy)
  have h₂ := (ht.pow 2).sub (SmoothBounded.const (c : ℂ))
  have h₄ := ((ht.pow 4).sub ((SmoothBounded.const (6 * (c:ℂ))).mul (ht.pow 2))).add
    (SmoothBounded.const (3 * (c:ℂ)^2))
  have h := ((SmoothBounded.const g).mul h₄).add ((SmoothBounded.const m).mul h₂)
  have hw : Integrable (Y.indicator (fun _ => (1:ℂ))) (volume.restrict (cb x.val)) :=
    (integrable_const _).indicator hy
  simpa only [W,wick4,wick2,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_pow,id_eq] using h.weighted hw

theorem TraceBound.localP_regular {l : Blk} (B : TraceBound σ hσ {l})
    (g m : ℂ) (c ct : ℝ) (ζ : Field σ hσ {l}) : Regular (localP g m c ct ζ) :=
  ((B.potential_regular MeasurableSet.univ g m c).shift ζ).neg.exp.sub
    (B.potential_regular MeasurableSet.univ g m ct).neg.exp

end
end ConformalPhi4.BMS
