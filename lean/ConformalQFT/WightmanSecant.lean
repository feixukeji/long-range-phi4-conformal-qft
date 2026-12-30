import ConformalQFT.WightmanContinuation

/-! A continuous formula for normalized differences of projective
coordinates, also defined on the diagonal. It controls arbitrarily
short gaps in products of arbitrary length. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Projective
open Wick
noncomputable section
set_option maxHeartbeats 1150000
variable {A : Motion} {z w v : TubePoint} {L : End} {s : ℝ}

def chord (z w v : TubePoint) : Space := ![v 0,v 1,v 2,0,
  -((z 1+w 1)*v 1+(z 2+w 2)*v 2-(z 0+w 0)*v 0)/2]

def secant (L : End) (z w v : TubePoint) : TubePoint := fun i =>
  (L (chord z w v) (i.castAdd 2)-act L z i * L (chord z w v) 3) / denom L w

lemma chord_diff (h : w-z = s • v) : embed w - embed z = (s:ℂ) • chord z w v := by
  have h' (i) : w i-z i = (s:ℂ)*v i := by
    rw [← Complex.coe_smul] at h
    exact congrFun h i
  funext i
  fin_cases i
  · exact h' 0
  · exact h' 1
  · exact h' 2
  · simp [embed,chord]
  simp [embed,chord,sqr]
  linear_combination (z 0+w 0)/2 * h' 0 - (z 1+w 1)/2 * h' 1 - (z 2+w 2)/2 * h' 2

lemma act_diff (hz : denom L z ≠ 0) (hw : denom L w ≠ 0) (h : w-z = s • v) :
    act L w-act L z = s • secant L z w v := by
  have he := congrArg L (chord_diff h)
  rw [map_sub,map_smul] at he
  have he' (i) : L (embed w) i-L (embed z) i = (s:ℂ)*L (chord z w v) i := congrFun he i
  rw [← Complex.coe_smul]
  funext i
  rw [Pi.sub_apply,Pi.smul_apply,secant,smul_eq_mul,← mul_div_assoc,sub_eq_iff_eq_add,
    act,div_eq_iff hw,add_mul,div_mul_cancel₀ _ hw,mul_sub,← he',mul_left_comm (s:ℂ),
    ← he' 3]
  change _ = _ - _*(denom L w-denom L z) + _*denom L w
  rw [mul_sub,act,div_mul_cancel₀ _ hz]
  ring

@[simp] lemma secant_id (z w v : TubePoint) : secant (extend 1) z w v = v := by
  funext i; fin_cases i <;> simp [secant,chord,Fin.castAdd]

lemma tilt_smul (s : ℝ) (t : ℂ) (v : TubePoint) : tilt t (s • v) = s • tilt t v := by
  have h : back (s • v) = s • back v := by ext i; fin_cases i <;> simp [back]
  have h' : companion (s • v) = s • companion v := by
    ext i; fin_cases i <;> simp [companion]
  have he (x : R3) : wick (s • x) = s • wick x := by
    funext i
    fin_cases i <;> simp [wick,Complex.real_smul,mul_assoc]
  rw [tilt,h,h',he,he,smul_comm t s,tilt,smul_add]

lemma upper_smul (hv : v ∈ upper) (hs : 0 < s) : s • v ∈ upper := by
  change timelike (imag _)
  rw [imag_smul]
  exact time_smul hv hs

lemma timeStep_smul (s : ℝ) : timeStep s = s • timeStep 1 := by
  funext i
  fin_cases i <;> simp [timeStep,wick,Complex.real_smul]

lemma step_upper : timeStep 1 ∈ upper := wick_upper.mpr (by simp)

lemma spine_compact : IsCompact spine := isCompact_Icc.image (by fun_prop)

@[fun_prop] lemma continuous_embed : Continuous embed := continuous_iff_continuousAt.mpr
  fun z => (embed_analytic z).continuousAt

@[fun_prop] lemma cont_chord {X : Type} [TopologicalSpace X] {a b c : X → TubePoint}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x => chord (a x) (b x) (c x)) := by
  apply continuous_pi
  intro i; fin_cases i <;> simp [chord] <;> fun_prop

@[fun_prop] lemma cont_tilt {X : Type} [TopologicalSpace X] {t : X → ℂ} {a : X → TubePoint}
    (ht : Continuous t) (ha : Continuous a) :
    Continuous (fun x => tilt (t x) (a x)) := by
  have h : Continuous (fun x => back (a x)) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i; fin_cases i <;> simp <;> fun_prop
  have h' : Continuous (fun x => companion (a x)) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i; fin_cases i <;> simp <;> fun_prop
  unfold tilt
  fun_prop

end
end ConformalQFT.Spacetime.Projective
