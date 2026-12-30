import ConformalPhi4.Limit.RootStart
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! 方向喷射的可测性。只要求各直线在原点附近为 C²。
差商用分量上极限作可测延拓，无须各直线有公共的光滑邻域。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Classical

def seqValue (f : ℕ → ℂ) : ℂ :=
  ⟨limsup (fun n => (f n).re) atTop,limsup (fun n => (f n).im) atTop⟩

lemma seqValue_eq {f : ℕ → ℂ} {x : ℂ} (h : Tendsto f atTop (𝓝 x)) : seqValue f = x :=
  Complex.ext (Complex.continuous_re.continuousAt.tendsto.comp h).limsup_eq
    (Complex.continuous_im.continuousAt.tendsto.comp h).limsup_eq

lemma seqValue_meas {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℕ → ℂ}
    (hm : ∀ n, Measurable fun z => f z n) : Measurable fun z => seqValue (f z) := by
  have hr := Measurable.limsup (fun n => Complex.continuous_re.measurable.comp (hm n))
  have hi := Measurable.limsup (fun n => Complex.continuous_im.measurable.comp (hm n))
  exact (show Continuous (fun p : ℝ × ℝ => (⟨p.1,p.2⟩:ℂ)) from
    Complex.equivRealProdCLM.symm.continuous).measurable.comp (hr.prodMk hi)

def epsSeq (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
def diffVal (f : ℝ → ℂ) (t : ℝ) :=
  seqValue fun n => (epsSeq n)⁻¹ • (f (t+epsSeq n)-f t)

lemma diffVal_eq {f : ℝ → ℂ} {t : ℝ} (hd : DifferentiableAt ℝ f t) :
    diffVal f t = deriv f t := by
  have he : Tendsto epsSeq atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (show 0 < epsSeq n by unfold epsSeq; positivity).ne'⟩
  exact seqValue_eq (hd.hasDerivAt.tendsto_slope_zero.comp he)

lemma diffVal_meas {Ω : Type*} [MeasurableSpace Ω] {F : Ω → ℝ → ℂ}
    (hm : ∀ t, Measurable fun z => F z t) (t : ℝ) :
    Measurable fun z => diffVal (F z) t :=
  seqValue_meas (f := fun z n => (epsSeq n)⁻¹ • (F z (t+epsSeq n)-F z t))
    (fun n => ((hm (t+epsSeq n)).sub (hm t)).const_smul (epsSeq n)⁻¹)

lemma measurable_second {Ω : Type*} [MeasurableSpace Ω] {F : Ω → ℝ → ℂ}
    (hm : ∀ t, Measurable fun z => F z t) (hd : ∀ z, ContDiffAt ℝ 2 (F z) 0) :
    Measurable fun z => deriv (deriv (F z)) 0 := by
  convert! diffVal_meas (F := fun z => diffVal (F z)) (diffVal_meas hm) 0 using 1
  funext z
  symm
  have he : diffVal (F z) =ᶠ[𝓝 0] deriv (F z) :=
    ((hd z).eventually (by norm_num)).mono fun _ h => diffVal_eq (h.differentiableAt (by norm_num))
  have h' : ContDiffAt ℝ 1 (deriv (F z)) 0 := (hd z).derivWithin (by norm_num)
  exact (diffVal_eq ((h'.congr_of_eventuallyEq he).differentiableAt one_ne_zero)).trans he.deriv_eq

lemma diag_second (F : Sm → ℂ) (u : Sm) :
    d₂ F u u = deriv (deriv (fun t : ℝ => F (t • u))) 0 := by
  have he (t : ℝ) : deriv (fun s : ℝ => F (t • u + s • u)) 0 =
      deriv (fun r : ℝ => F (r • u)) t := by
    simp only [← add_smul]
    simpa only [add_zero] using deriv_comp_const_add (fun r : ℝ => F (r • u)) t 0
  rw [d₂,funext he]

lemma rootDir_meas (D : DCutoff) : Measurable (fun z : E3 => rootDir D (euclid z)) := by
  refine meas_iff.mpr fun x => ?_
  change Measurable fun z => (rootNorm D)⁻¹ * D.g (euclid x - euclid z)
  exact (D.smooth.continuous.measurable.comp
    (measurable_const.sub euclid.continuous.measurable)).const_mul _

end
end ConformalPhi4.Limit
