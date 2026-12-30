import ConformalQFT.WightmanCovariance

/-! Euclidean rotations acting on complex points. If two rotations and
two orderings both place a tuple in the tube, their scalar functions
agree. The real Wick coordinates of the two lines are related by the
same rotations and permutation at every real parameter. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped ComplexConjugate
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1300000
variable {n : ℕ} {z : Points n} {a b : TubePoint}
abbrev AxisMap := R3 ≃ₗᵢ[ℝ] R3

def combine (x y : R3) : TubePoint := wick x + Complex.I • wick y

lemma back_combine (x y : R3) : back (combine x y) = x := by
  ext i
  fin_cases i <;> simp [combine,back,wick]

lemma companion_combine (x y : R3) : companion (combine x y) = y := by
  ext i
  fin_cases i <;> simp [combine,companion,wick]

lemma combine_original (a : TubePoint) : combine (back a) (companion a) = a :=
  congrFun (line_end (n := 1) (fun _ => a)) 0

@[fun_prop] lemma continuous_back : Continuous back := by
  unfold back
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i; fin_cases i <;> simp <;> fun_prop

@[fun_prop] lemma continuous_companion : Continuous companion := by
  unfold companion
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i; fin_cases i <;> simp <;> fun_prop

def changeAxes (R : AxisMap) (a : TubePoint) := combine (R (back a)) (R (companion a))
def changeAll (R : AxisMap) (z : Points n) := changeAxes R ∘ z

@[fun_prop] lemma change_cont (R : AxisMap) : Continuous (changeAxes R) := by
  unfold changeAxes combine
  fun_prop

@[fun_prop] lemma changeAll_cont (R : AxisMap) : Continuous (changeAll (n := n) R) :=
  continuous_pi fun i => (change_cont R).comp (continuous_apply i)

lemma change_id (z : Points n) : changeAll (LinearIsometryEquiv.refl ℝ R3) z = z :=
  funext fun _ => combine_original _

lemma change_sub (R : AxisMap) (a b : TubePoint) :
    changeAxes R a - changeAxes R b = changeAxes R (a-b) := by
  have h : back (a-b) = back a - back b := by ext i; fin_cases i <;> simp [back]
  have h' : companion (a-b) = companion a - companion b := by
    ext i; fin_cases i <;> simp [companion]
    ring
  simp only [changeAxes,combine,h,h',map_sub,wick_sub,smul_sub]
  abel

def realLine (z : Points n) (t : ℝ) : Sites n := fun i => back (z i)+t • companion (z i)

lemma line_change (R : AxisMap) (z : Points n) (t : ℝ) :
    lineTo (changeAll R z) t = rotate (R ∘ realLine z t) := by
  rw [line_real]
  simp only [changeAll,changeAxes,Function.comp_def,back_combine,companion_combine,realLine,
    map_add,map_smul]

lemma axes_moments {S : Moments} (h1 : E1 S) (h3 : E3 S) (R Q : AxisMap) (p : Equiv.Perm (Fin n))
    (x : Sites n) (hx : ordered (R ∘ x)) :
    S n (R ∘ x) = S n (Q ∘ (x ∘ p)) := by
  have hc : x ∈ Conf (Fin n) R3 := fun i j h =>
    hx.injective (congrArg (fun u : R3 => R u 0) h)
  have hr : S n (R ∘ x) = S n x := by
    simpa only [Function.comp_def,add_zero] using h1 n R 0 x hc
  have hq : S n (Q ∘ (x ∘ p)) = S n (x ∘ p) := by
    simpa only [Function.comp_def,add_zero] using h1 n Q 0 (x ∘ p) (hc.comp p.injective)
  rw [hr,hq,h3 n p x hc]

variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν)
    (hd : Δ ≤ 1)
include hi hc hv he hd

lemma rotated_equal (R Q : AxisMap) (p : Equiv.Perm (Fin n))
    (hr : changeAll R z ∈ tube n) (hq : changeAll Q (z ∘ p) ∈ tube n) :
    scalar V (changeAll R z) = scalar V (changeAll Q (z ∘ p)) := by
  let a := changeAll R z
  let b := changeAll Q (z ∘ p)
  have h (w : Points n) : Continuous (lineTo w) :=
    continuous_iff_continuousAt.mpr fun t => (line_analytic w t).continuousAt
  obtain ⟨D,ho,hc',hs,h₀,h₁⟩ := line_domain (((tube_open n).preimage (h a)).inter
    ((tube_open n).preimage (h b)))
    (fun _ ht => ⟨Projective.line_tube hr ht,Projective.line_tube hq ht⟩)
  have hF : AnalyticOnNhd ℂ (scalar V ∘ lineTo a) D := fun t ht =>
    (scalar_analytic hi hc hv he hd n _ (hs ht).1).comp (line_analytic _ _)
  have hG : AnalyticOnNhd ℂ (scalar V ∘ lineTo b) D := fun t ht =>
    (scalar_analytic hi hc hv he hd n _ (hs ht).2).comp (line_analytic _ _)
  have hEq : EqOn (scalar V ∘ lineTo a) (scalar V ∘ lineTo b) D := by
    refine identity_real hc' h₀ hF hG ?_
    have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    filter_upwards [ht.eventually (ho.mem_nhds h₀)] with t ht
    have ha : lineTo (changeAll R z) t ∈ tube n := (hs ht).1
    have hb : lineTo (changeAll Q (z ∘ p)) t ∈ tube n := (hs ht).2
    rw [line_change,ordered_tube] at ha hb
    simp only [a,b,Function.comp_apply,zero_add,line_change]
    exact (scalar_wick hi hc hv he hd (euclidean hi hc) ha).trans
      ((congrArg Complex.ofReal (axes_moments (euclidean hi hc) (symmetric hc) R Q p _ ha)).trans
        (scalar_wick hi hc hv he hd (euclidean hi hc) hb).symm)
  simpa only [Function.comp_apply,line_end] using! hEq h₁

lemma rotated_invariant (R : AxisMap) (hz : z ∈ tube n) (hr : changeAll R z ∈ tube n) :
    scalar V z = scalar V (changeAll R z) := by
  have hh := rotated_equal hi hc hv he hd (z := z) (LinearIsometryEquiv.refl ℝ R3) R
    (Equiv.refl _) (by rwa [change_id]) hr
  rwa [change_id] at hh

end
end ConformalQFT.Spacetime.Wick
