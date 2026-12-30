import ConformalPhi4.Limit.Stationary
import ConformalPhi4.Limit.Weak

/-! 两次弱极限保留检验函数空间上连续线性作用的不变性。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Abstract (HasExp lap)
open Limit

variable {ν : Law} {T : Test →L[ℝ] Test}

def act (T : Test →L[ℝ] Test) (φ : Field R3) : Field R3 :=
  (φ : Test →L[ℝ] ℝ).comp T

theorem act_meas (T : Test →L[ℝ] Test) : Measurable (act T) :=
  (WeakDual.continuous_of_continuous_eval (g := act T) fun f =>
    FieldBorel.cont_ev (T f)).measurable

def Invariant (ν : Law) (T : Test →L[ℝ] Test) := ν.map (act T) = ν

theorem Invariant.of_lap [IsProbabilityMeasure ν] (he : HasExp ν)
    (h : ∀ f : Test, HasCompactSupport f → lap ν (T f) = lap ν f) : Invariant ν T := by
  have := Measure.isProbabilityMeasure_map (μ := ν) (act_meas T).aemeasurable
  refine Eq.symm (laplace_unique he (η := ν.map (act T)) fun f hf => ?_)
  rw [← h f hf, Abstract.lap, Abstract.lap,
    integral_map (act_meas T).aemeasurable (FieldBorel.cont_ev f).measurable.exp.aestronglyMeasurable]
  rfl

theorem Invariant.lap_eq (h : Invariant ν T) (f : Test) :
    lap ν (T f) = lap ν f := by
  unfold Abstract.lap
  conv_rhs => rw [← (show ν.map (act T) = ν from h),
    integral_map (act_meas T).aemeasurable (FieldBorel.cont_ev f).measurable.exp.aestronglyMeasurable]
  rfl

theorem Invariant.law (h : Invariant ν T) {n : ℕ} {f g : Fin n → Test}
    (hg : ∀ i, g i = T (f i)) :
    ν.map (fun φ i => φ (g i)) = ν.map (fun φ i => φ (f i)) := by
  have he : (fun φ : Field R3 => fun i => φ (g i)) =
      (fun φ : Field R3 => fun i => φ (f i)) ∘ act T := by
    funext φ i; rw [hg]; rfl
  rw [he, ← Measure.map_map (measurable_pi_lambda _ fun i =>
    (FieldBorel.cont_ev (f i)).measurable) (act_meas T), show ν.map (act T) = ν from h]

private def char (v : Law) (f : Test) :=
  ∫ φ, Complex.exp (φ f * Complex.I) ∂v

private lemma char_map (v : Law) (f : Test) : char (v.map (act T)) f = char v (T f) := by
  unfold char
  have hm := (FieldBorel.cont_ev f).measurable
  rw [integral_map (f := fun φ : Field R3 => Complex.exp (φ f * Complex.I)) (act_meas T).aemeasurable
    (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hm).mul_const _)).aestronglyMeasurable]
  rfl

theorem Invariant.weak {ι : Type} {l : Filter ι} [l.NeBot] {u : ι → Law}
    (hp : ∀ i, IsProbabilityMeasure (u i)) (hv : IsProbabilityMeasure ν)
    (hw : WeakLim u l ν) (h : ∀ i, Invariant (u i) T) : Invariant ν T := by
  let p : ι → ProbabilityMeasure (Field R3) := fun i => ⟨u i,hp i⟩
  have ht : Tendsto p l (𝓝 (⟨ν,hv⟩ : ProbabilityMeasure (Field R3))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hw
  have hc (f : Test) : Tendsto (fun i => char (u i) f) l (𝓝 (char ν f)) :=
    ((WeakConv.char_meas_cont f).tendsto _).comp ht
  have := Measure.isProbabilityMeasure_map (μ := ν) (act_meas T).aemeasurable
  apply FieldBorel.ext_charFun
  intro f
  change char (ν.map (act T)) f = char ν f
  rw [char_map]
  refine tendsto_nhds_unique ((hc (T f)).congr fun i => ?_) (hc f)
  rw [← char_map, show (u i).map (act T) = u i from h i]

variable {D : DCutoff} {Δ g μ : ℝ} {L n m q : ℕ}

theorem Invariant.limit (hl : D.IsLimit Δ g μ L ν)
    (h : ∀ {n m q : ℕ} {v : Law}, D.IsCut Δ g μ L n m q v → Invariant v T) :
    Invariant ν T := by
  obtain ⟨c,v,hc,hv,hν,hw⟩ := hl
  refine Invariant.weak (u := Function.uncurry v) (fun i => (hv i.1 i.2).1) hν hw fun i =>
    Invariant.weak (u := c i.1 i.2) (fun j => ?_) (hv i.1 i.2).1 (hv i.1 i.2).2 fun j => h (hc _ _ _)
  obtain ⟨_,_,_,_,_,_,hp,_⟩ := hc i.1 i.2 j
  exact hp

lemma cut_exp (hL : 1 ≤ L) (hg : 0 < g) (h : D.IsCut Δ g μ L n m q ν) : HasExp ν := by
  obtain ⟨_,law⟩ := D.exists_gaussian Δ hL (n+m) q
  exact fun _ hf => (cut_laplace hL hg h law hf).1

def shiftTest (y : R3) : Test →L[ℝ] Test := SchwartzMap.compSubConstCLM ℝ y

theorem translation (hL : 1 ≤ L) (hg : 0 < g) (hl : D.IsLimit Δ g μ L ν) (y : R3) :
    Invariant ν (shiftTest y) := by
  refine Invariant.limit hl fun {n m q v} h => ?_
  have : IsProbabilityMeasure v := by obtain ⟨_,_,_,_,_,_,hp,_⟩ := h; exact hp
  exact Invariant.of_lap (cut_exp hL hg h) fun _ hf => (cut_lap_tr hL hg h hf y).2

end
end ConformalPhi4.Point
