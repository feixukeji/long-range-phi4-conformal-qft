import ConformalQFT.WightmanSecant

/-! Joint continuity at the identity, including the normalized secant
on the diagonal and the path of complexified transformations. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Projective
open Wick
noncomputable section
set_option maxHeartbeats 1200000
variable {X : Type} [TopologicalSpace X] {x : X} {A : X → Motion}
    {u v : X → Space} {a b c : X → TubePoint} {t : X → ℂ}

@[fun_prop] lemma cont_bil (hu : ContinuousAt u x) (hv : ContinuousAt v x) :
    ContinuousAt (fun y => bil (u y) (v y)) x := by
  have h (i j) := (continuousAt_pi.mp hu i).mul (continuousAt_pi.mp hv j)
  exact ((((h 1 1).add (h 2 2)).sub (h 0 0)).add (h 3 4)).add (h 4 3)

lemma cont_extend (hA : ContinuousAt A x) (hu : ContinuousAt u x) :
    ContinuousAt (fun y => extend (A y) (u y)) x := by
  refine continuousAt_pi.mpr fun i => ?_
  simp only [extend_apply]
  have h (i j : Fin 5) : ContinuousAt (fun y => (A y).val i j) x :=
    (show Continuous (fun B : GroupMatrix => B i j) from continuous_id.matrix_elem i j).continuousAt.comp
      (continuous_subtype_val.continuousAt.comp hA)
  exact tendsto_finsetSum _ fun j _ => ((Complex.continuous_ofReal.continuousAt.comp
    (h i j)).mul (continuousAt_pi.mp hu j)).tendsto

lemma cont_normal (hA : ContinuousAt A x) : ContinuousAt (fun y => normal (A y)) x :=
  continuousAt_const.add (cont_extend hA continuousAt_const)

lemma cont_reflection (hu : ContinuousAt u x) (hv : ContinuousAt v x) (h : bil (v x) (v x) ≠ 0) :
    ContinuousAt (fun y => reflection (v y) (u y)) x :=
  hu.sub (((continuousAt_const.mul (cont_bil hu hv)).div (cont_bil hv hv) h).smul hv)

lemma cont_axis (hA : ContinuousAt A x) (ht : ContinuousAt t x) :
    ContinuousAt (fun y => pathAxis (A y) (t y)) x := by
  have hn := cont_normal hA
  have h := (continuousAt_pi.mp hn 0).smul (continuousAt_const (y := unitTime))
  exact h.add ((continuousAt_const.mul ht).smul (hn.sub h))

def Joint (L : X → End) (x : X) :=
  ∀ u : X → Space, ContinuousAt u x → ContinuousAt (fun y => L y (u y)) x

lemma joint_path (hA : ContinuousAt A x) (ha : A x = 1) (ht : ContinuousAt t x) :
    Joint (fun y => pathMap (A y) (t y)) x := by
  have hn : bil (normal (A x)) (normal (A x)) ≠ 0 := by rw [ha]; exact normal_one
  intro u hu
  exact cont_reflection (cont_reflection (cont_extend hA hu) (cont_normal hA) hn)
    (cont_axis hA ht) (by simpa only [pathAxis,ha,axis_one] using normal_one)

lemma joint_motion (hA : ContinuousAt A x) : Joint (fun y => extend (A y)) x :=
  fun _ hu => cont_extend hA hu

variable {L : X → End}

lemma Joint.den (h : Joint L x) (ha : ContinuousAt a x) :
    ContinuousAt (fun y => denom (L y) (a y)) x :=
  continuousAt_pi.mp (h _ (continuous_embed.continuousAt.comp ha)) 3

lemma Joint.image (h : Joint L x) (ha : ContinuousAt a x) (hp : denom (L x) (a x) ≠ 0) :
    ContinuousAt (fun y => act (L y) (a y)) x :=
  continuousAt_pi.mpr fun i =>
    (continuousAt_pi.mp (h _ (continuous_embed.continuousAt.comp ha)) (i.castAdd 2)).div (h.den ha) hp

lemma Joint.diff (h : Joint L x) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hp : denom (L x) (a x) ≠ 0) (hq : denom (L x) (b x) ≠ 0) :
    ContinuousAt (fun y => secant (L y) (a y) (b y) (c y)) x := by
  have ht := h _ (cont_chord ha hb hc).continuousAt
  have hu := h.image ha.continuousAt hp
  exact continuousAt_pi.mpr fun i =>
    ((continuousAt_pi.mp ht (i.castAdd 2)).sub ((continuousAt_pi.mp hu i).mul
      (continuousAt_pi.mp ht 3))).div (h.den hb.continuousAt) hq

lemma Joint.tuple {n : ℕ} {z : X → Points n} (h : Joint L x) (hz : ContinuousAt z x)
    (hp : valid (L x) (z x)) : ContinuousAt (fun y => mapped (L y) (z y)) x :=
  continuousAt_pi.mpr fun i => h.image (continuousAt_pi.mp hz i) (pos_ne (hp i))

lemma Joint.weight {n : ℕ} {z : X → Points n} (h : Joint L x) (hz : ContinuousAt z x)
    (hp : valid (L x) (z x)) (Δ : ℝ) : ContinuousAt (fun y => multiplier Δ (L y) (z y)) x := by
  unfold multiplier ContinuousAt
  refine tendsto_finsetProd _ fun i _ => ?_
  have hf : AnalyticAt ℂ (factor Δ) (denom (L x) (z x i)) :=
    analyticAt_id.cpow analyticAt_const (Or.inl (hp i))
  exact hf.continuousAt.comp (f := fun y => denom (L y) (z y i)) (h.den (continuousAt_pi.mp hz i))

@[simp] lemma path_identity (t : ℂ) : pathMap 1 t = extend 1 := by
  apply LinearMap.ext
  intro u
  rw [pathMap,deform_one,extend_one]

end
end ConformalQFT.Spacetime.Projective
