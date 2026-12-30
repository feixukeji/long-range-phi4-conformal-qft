import ConformalQFT.Definitions
import ConformalPhi4.FieldBorel

/-! Affine transport of the reflection form, including the two orientations
of every plane. The transformation acts on the test space before duality. -/

open MeasureTheory Set Filter Topology
open scoped SchwartzMap ComplexConjugate InnerProductSpace
namespace ConformalQFT
open ConformalPhi4
noncomputable section
set_option maxHeartbeats 1100000

variable {Δ : ℝ} {ν : Law} {H : Plane}

@[simp] lemma pull_apply (A : R3 ≃ₗᵢ[ℝ] R3) (c : R3) (f : Test) (x : R3) :
    pull A c f x = f (A x + c) := by
  change f (A x - -c) = _
  rw [sub_neg_eq_add]

lemma act_continuous (T : Test →L[ℝ] Test) : Continuous (act T) :=
  WeakDual.continuous_of_continuous_eval (g := act T) fun f =>
    FieldBorel.cont_ev (T f)

lemma action_preserves [IsProbabilityMeasure ν] (T : Test →L[ℝ] Test)
    (h : ∀ (n : ℕ) (f : Fin n → Test),
      ν.map (fun φ : Config => fun i => φ (T (f i))) =
      ν.map (fun φ : Config => fun i => φ (f i))) : MeasurePreserving (act T) ν ν := by
  have hm := (act_continuous T).measurable
  have := Measure.isProbabilityMeasure_map (μ := ν) hm.aemeasurable
  refine ⟨hm,FieldBorel.ext_charFun fun f => ?_⟩
  have h1 := h 1 (fun _ => f)
  let a : (Fin 1 → ℝ) → ℂ := fun y => Complex.exp (y 0 * Complex.I)
  have ha : Measurable a := by unfold a; fun_prop
  have he := congrArg (fun μ => ∫ y, a y ∂μ) h1
  have heval (g : Test) : Measurable (fun φ : Config => fun _ : Fin 1 => φ g) :=
    measurable_pi_lambda _ fun _ => (FieldBorel.cont_ev g).measurable
  simp only [integral_map (heval (T f)).aemeasurable ha.aestronglyMeasurable,
    integral_map (heval f).aemeasurable ha.aestronglyMeasurable] at he
  have hc : Continuous (fun φ : Config => Complex.exp (↑(φ f) * Complex.I)) :=
    ((Complex.continuous_ofReal.comp (FieldBorel.cont_ev f)).mul continuous_const).cexp
  exact (integral_map hm.aemeasurable hc.aestronglyMeasurable).trans he

lemma pull_preserves [IsProbabilityMeasure ν] (h : IsScaleInvariantField Δ ν)
    (A : R3 ≃ₗᵢ[ℝ] R3) (c : R3) : MeasurePreserving (act (pull A c)) ν ν := by
  refine action_preserves _ fun n f => ?_
  let g : Fin n → Test := fun i => SchwartzMap.compSubConstCLM ℝ (-c) (f i)
  exact (h.rot A n g (fun i => pull A c (f i)) (fun _ _ => rfl)).trans
    (h.transl (-c) n f g (fun _ _ => rfl))

namespace Plane

def time : Plane := ⟨EuclideanSpace.single 0 1,by simp,0⟩

@[simp] theorem time_side (x : R3) : x ∈ time.side ↔ 0 < x 0 := by
  simp [time,side,EuclideanSpace.inner_single_left]

lemma linear_apply (H : Plane) (x : R3) :
    H.linear x = x - (2 * ⟪H.normal,x⟫_ℝ) • H.normal := by
  rw [linear,Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,
    H.unit]
  simp [mul_smul,two_smul]

lemma theta_apply (H : Plane) (x : R3) :
    H.θ x = x - (2 * (⟪H.normal,x⟫_ℝ - H.offset)) • H.normal := by
  rw [θ,linear_apply,shift,mul_sub,sub_smul]
  abel

@[simp] lemma test_apply (H : Plane) (f : Test) (x : R3) :
    H.test f x = f (H.θ x) := pull_apply ..

lemma involutive (H : Plane) : Function.Involutive H.θ := by
  intro x
  rw [θ,θ,map_add,show H.linear (H.linear x) = x from Submodule.reflection_reflection _ _,
    shift,map_smul,show H.linear H.normal = -H.normal from
      Submodule.reflection_orthogonalComplement_singleton_eq_neg _,
    smul_neg,add_assoc,neg_add_cancel,add_zero]

lemma involutive_field (H : Plane) : Function.Involutive H.reflect := by
  intro φ
  apply ContinuousLinearMap.ext
  intro f
  change φ (H.test (H.test f)) = φ f
  congr 1
  ext x
  rw [test_apply,test_apply,H.involutive x]

lemma preserves [IsProbabilityMeasure ν] (h : IsScaleInvariantField Δ ν) (H : Plane) :
    MeasurePreserving H.reflect ν ν := pull_preserves h H.linear H.shift

def align (H : Plane) : R3 ≃ₗᵢ[ℝ] R3 :=
  (Submodule.span ℝ ({time.normal-H.normal} : Set R3))ᗮ.reflection

lemma align_normal (H : Plane) : H.align time.normal = H.normal :=
  Submodule.reflection_sub (time.unit.trans H.unit.symm)

def origin (H : Plane) : R3 := H.offset • H.normal
def chart (H : Plane) (x : R3) : R3 := H.align x + H.origin
def transport (H : Plane) := pull H.align H.origin

lemma coordinate (H : Plane) (x : R3) :
    ⟪H.normal,H.chart x⟫_ℝ = ⟪time.normal,x⟫_ℝ + H.offset := by
  have he := H.align.inner_map_map time.normal x
  rw [H.align_normal] at he
  rw [chart,inner_add_right,he,origin,real_inner_smul_right,real_inner_self_eq_norm_sq,H.unit]
  ring

lemma chart_side (H : Plane) (x : R3) : H.chart x ∈ H.side ↔ x ∈ time.side := by
  change H.offset < ⟪H.normal,H.chart x⟫_ℝ ↔ (0:ℝ) < ⟪time.normal,x⟫_ℝ
  rw [coordinate]
  exact lt_add_iff_pos_left _

lemma chart_reflect (H : Plane) (x : R3) : H.θ (H.chart x) = H.chart (time.θ x) := by
  rw [theta_apply,coordinate,add_sub_cancel_right,theta_apply,
    show time.offset = 0 from rfl,sub_zero,chart,chart,map_sub,map_smul,align_normal]
  abel

lemma transport_inside {f : Test} (hf : Inside H.side f) :
    Inside time.side (H.transport f) := by
  let e := H.align.toHomeomorph.trans (Homeomorph.addRight H.origin)
  have he : ⇑(H.transport f) = f ∘ e := by funext x; exact pull_apply ..
  refine ⟨he ▸ ?_,?_⟩
  · exact hf.1.comp_homeomorph e
  · rw [he]
    intro x hx
    apply (H.chart_side x).mp
    exact hf.2 ((tsupport_comp_subset_preimage _ e.continuous) hx)

lemma conjugate (H : Plane) (φ : Config) :
    H.reflect (act H.transport φ) = act H.transport (time.reflect φ) := by
  apply ContinuousLinearMap.ext
  intro f
  change φ (H.transport (H.test f)) = φ (time.test (H.transport f))
  congr 1
  ext x
  simp only [transport,pull_apply,test_apply]
  exact congrArg f (H.chart_reflect x)

end Plane

lemma character_continuous (f : Test) : Continuous (character f) :=
  ((Complex.continuous_ofReal.comp (FieldBorel.cont_ev f)).mul continuous_const).cexp

lemma form_transport [IsProbabilityMeasure ν] (h : IsScaleInvariantField Δ ν)
    (H : Plane) {F : Config → ℂ} (hf : Measurable F) :
    form ν H.reflect F F =
      form ν Plane.time.reflect (F ∘ act H.transport) (F ∘ act H.transport) := by
  have hp := pull_preserves h H.align H.origin
  change MeasurePreserving (act H.transport) ν ν at hp
  have hm : Measurable H.reflect := (act_continuous H.test).measurable
  have hm' : Measurable (fun φ => conj (F (H.reflect φ)) * F φ) :=
    (Complex.continuous_conj.measurable.comp (hf.comp hm)).mul hf
  unfold form
  conv_lhs =>
    rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hm'.aestronglyMeasurable]
  simp only [Function.comp_apply,H.conjugate]

theorem all_planes [IsProbabilityMeasure ν] (hi : IsScaleInvariantField Δ ν)
    (hc : CharacterPositive ν Plane.time) (H : Plane) : CharacterPositive ν H := by
  intro n f a F
  have hm : Measurable F := (continuous_finsetSum _ fun j _ =>
    continuous_const.mul (character_continuous (f j).val)).measurable
  rw [form_transport hi H hm]
  exact hc n (fun i => ⟨H.transport (f i).val,Plane.transport_inside (f i).property⟩) a

end
end ConformalQFT
