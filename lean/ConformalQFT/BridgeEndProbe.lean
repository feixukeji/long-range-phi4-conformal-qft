import ConformalQFT.BridgeEndTerminal

/-! The reference covariance fixes the Wick constant. The shape and
amplitude of the central probe can be chosen independently of it. -/
namespace ConformalQFT.Lattice.Bridge.End
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Local bare project observe region sees_self wrap_off)
open UV (central project_central probe_confined probeAt changePrice)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
set_option Elab.async false

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
    (A : D.Dynamics P ε) (y : A.S.rg.Point) {a : ℕ} [NeZero a]
    (h : A.S.rg.size y ≤ 1) {K : Activities a}

lemma off_kernel (hk : Local K) (U : DCutoff) (t : ℝ)
    {X : Finset (Volume.Site a)} (hx : 0 ∉ X) : K X (probeAt U t a) = K X 0 := by
  have he : Disjoint (project a central) X := by rwa [project_central,disjoint_singleton_left]
  have hu := hk.off (probe_confined U t) he 0
  rw [zero_add] at hu
  exact hu

lemma off_weight (c : ℝ) (U : DCutoff) (t : ℝ) {i : Volume.Site a} (hi : i ≠ 0) :
    onSite A y c (probeAt U t a) i = onSite A y c 0 i := by
  have he : Disjoint (project a central) {i} := by
    rw [project_central,disjoint_singleton_right]
    simpa using hi
  let : MeasurableSpace Sm := MeasurableSpace.comap (observe (region 1 {i})) inferInstance
  have hm := (sees_self {i}).bare (A.S.rg.gbar + y.1) y.2.1 c (mem_singleton_self i)
  obtain ⟨f,_,hf⟩ := hm.exists_eq_measurable_comp
  have hw := wrap_off (probe_confined U t) he 0
  rw [zero_add] at hw
  exact (congrFun hf (probeAt U t a)).trans ((congrArg f hw).trans (congrFun hf 0).symm)

lemma central_weight (ha : 3 ≤ a) (U : DCutoff) (t : ℝ) :
    onSite A y (a := a) (A.J.D.cov.C 0) (probeAt U t a) 0 =
      (Real.exp (probeChange A y U t) : ℂ) * onSite A y (A.J.D.cov.C 0) (a := a) 0 0 := by
  let c := A.J.D.cov.C 0
  let w := fun φ => Volume.action (a := a) (A.S.rg.gbar + y.1) y.2.1 c φ
  have hoff (i : Volume.Site a) (hi : i ≠ 0) : w 0 i = w (probeAt U t a) i := by
    have he := off_weight A y c U t hi
    unfold onSite bare at he
    exact neg_injective (Real.exp_injective (Complex.ofReal_injective he.symm))
  have hh : w 0 0 - w (probeAt U t a) 0 = probeChange A y U t := by
    rw [← sum_eq_single_of_mem 0 (mem_univ _) (f := fun i => w 0 i - w (probeAt U t a) i)
      (fun i _ hi => sub_eq_zero.mpr (hoff i hi)),sum_sub_distrib]
    unfold w c probeChange
    rw [Volume.wick_eq A,Volume.sum_action D,Volume.sum_action D]
    exact UV.action_change ha U _ _ _ _
  rw [← hh]
  change (Real.exp (-(w (probeAt U t a) 0)) : ℂ) = _ * (Real.exp (-(w 0 0)) : ℂ)
  rw [← Complex.ofReal_mul,← Real.exp_add]
  congr 2
  ring

include h in
lemma change_bound (U : DCutoff) (t : ℝ) :
    |probeChange A y U t| ≤ changePrice U P t * ε := by
  have hh := good A y h
  have hg : |A.S.rg.gbar + y.1| ≤ P.coeff*ε := (hh.A0 (half_pos A.S.pos)).2
  have hm : |6 * A.J.D.cov.C 0 * (A.S.rg.gbar + y.1) - y.2.1| ≤ P.coeff * ε := by
    rw [abs_sub_comm,mul_right_comm]
    exact hh.c2
  unfold probeChange UV.firstOrder
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_neg,abs_pow,abs_mul,abs_mul,abs_pow]
  refine (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg (by positivity)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity))
      (abs_nonneg _))).trans_eq ?_
  unfold changePrice
  ring

end
end ConformalQFT.Lattice.Bridge.End
