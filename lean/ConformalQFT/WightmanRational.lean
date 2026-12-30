import ConformalQFT.WightmanFactors

/-! Analytic dependence of the complex projective chart on positions
and on the interpolation parameter. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Projective
open Wick
noncomputable section
set_option maxHeartbeats 1300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}
    {n : ℕ} {u v : E → Space} {z : E → Points n} {A : Motion}

lemma embed_analytic (a : TubePoint) : AnalyticAt ℂ embed a := by
  have hp (i : Fin 3) : AnalyticAt ℂ (fun b : TubePoint => b i) a :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).analyticAt _
  refine analyticAt_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact hp 0
  · exact hp 1
  · exact hp 2
  · exact analyticAt_const
  · exact ((((hp 1).pow 2 |>.add ((hp 2).pow 2)).sub ((hp 0).pow 2)).neg).div
      (analyticAt_const (v := (2:ℂ))) (by norm_num)

lemma bil_analytic (hu : AnalyticAt ℂ u x) (hv : AnalyticAt ℂ v x) :
    AnalyticAt ℂ (fun t => bil (u t) (v t)) x := by
  have h (i) := (analyticAt_pi_iff.mp hu i).mul (analyticAt_pi_iff.mp hv i)
  exact ((((h 1).add (h 2)).sub (h 0)).add
    ((analyticAt_pi_iff.mp hu 3).mul (analyticAt_pi_iff.mp hv 4))).add
      ((analyticAt_pi_iff.mp hu 4).mul (analyticAt_pi_iff.mp hv 3))

lemma linear_analytic (A : End) (hu : AnalyticAt ℂ u x) :
    AnalyticAt ℂ (fun t => A (u t)) x := (A.toContinuousLinearMap.analyticAt _).comp hu

lemma reflection_analytic (hu : AnalyticAt ℂ u x) (hv : AnalyticAt ℂ v x)
    (hn : bil (v x) (v x) ≠ 0) : AnalyticAt ℂ (fun t => reflection (v t) (u t)) x := by
  have hc := (analyticAt_const (v := (2:ℂ))).mul (bil_analytic hu hv)
  exact hu.sub ((hc.div (bil_analytic hv hv) hn).smul hv)

def pathAxis (A : Motion) (t : ℂ) := axis A (-Complex.I*t)
def pathMap (A : Motion) (t : ℂ) := deform A (-Complex.I*t)

lemma axis_analytic (A : Motion) (t : ℂ) : AnalyticAt ℂ (pathAxis A) t :=
  analyticAt_const.add ((analyticAt_const.mul analyticAt_id).smul analyticAt_const)

lemma path_analytic {t : ℂ} {u : ℂ → Space} (hu : AnalyticAt ℂ u t)
    (ht : bil (pathAxis A t) (pathAxis A t) ≠ 0) :
    AnalyticAt ℂ (fun s => pathMap A s (u s)) t :=
  reflection_analytic (linear_analytic (transverse A) hu) (axis_analytic A t) ht

def RegularAt (L : E → End) (x : E) :=
  ∀ u : E → Space, AnalyticAt ℂ u x → AnalyticAt ℂ (fun t => L t (u t)) x

variable {L : E → End}
lemma RegularAt.denom (h : RegularAt L x) {a : E → TubePoint} (ha : AnalyticAt ℂ a x) :
    AnalyticAt ℂ (fun s => Projective.denom (L s) (a s)) x :=
  analyticAt_pi_iff.mp (h _ ((embed_analytic _).comp ha)) 3

lemma RegularAt.act (h : RegularAt L x) {a : E → TubePoint} (ha : AnalyticAt ℂ a x)
    (hp : 0 < (Projective.denom (L x) (a x)).re) :
    AnalyticAt ℂ (fun s => Projective.act (L s) (a s)) x :=
  analyticAt_pi_iff.mpr fun i => (analyticAt_pi_iff.mp
    (h _ ((embed_analytic _).comp ha)) (i.castAdd 2)).div (h.denom ha) (pos_ne hp)

lemma RegularAt.mapped (h : RegularAt L x) (hz : AnalyticAt ℂ z x) (hp : valid (L x) (z x)) :
    AnalyticAt ℂ (fun s => Projective.mapped (L s) (z s)) x :=
  analyticAt_pi_iff.mpr fun i => h.act (analyticAt_pi_iff.mp hz i) (hp i)

lemma RegularAt.multiplier (h : RegularAt L x) (hz : AnalyticAt ℂ z x)
    (hp : valid (L x) (z x)) (Δ : ℝ) :
    AnalyticAt ℂ (fun s => Projective.multiplier Δ (L s) (z s)) x :=
  Finset.univ.analyticAt_fun_prod fun i _ =>
    (h.denom (analyticAt_pi_iff.mp hz i)).cpow analyticAt_const (Or.inl (hp i))

lemma constant_regular (L : End) (x : E) : RegularAt (fun _ => L) x :=
  fun _ hu => linear_analytic L hu

lemma mapped_analytic {L : End} {z : Points n} (hp : valid L z) : AnalyticAt ℂ (mapped L) z :=
  (constant_regular L z).mapped analyticAt_id hp

lemma multiplier_analytic (Δ : ℝ) {L : End} {z : Points n} (hp : valid L z) :
    AnalyticAt ℂ (multiplier Δ L) z :=
  (constant_regular L z).multiplier analyticAt_id hp Δ

end
end ConformalQFT.Spacetime.Projective
