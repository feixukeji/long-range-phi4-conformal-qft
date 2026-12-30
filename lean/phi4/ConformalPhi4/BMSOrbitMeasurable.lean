import ConformalPhi4.BMSOrbitBulk

/-! B9 中推前测度换元所需的规范活动度可测性。 -/
open MeasureTheory Finset
namespace ConformalPhi4.BMS.Orbit
open Flow Flow.FC Tiling Layers Classical
noncomputable section
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ} (O : Orbit P e)

theorem measurable_rep (i : ℕ) (p : Fin 3) : Measurable (O.rep i p) := by
  have hm : Measurable ((O.x i).w.rep p) := by
    apply Measurable.indicator _ Metric.isOpen_ball.measurableSet
    exact ((measurable_norm.pow_const (kernelExponent p)).inv).smul
      (Lp.stronglyMeasurable ((O.x i).w.data p)).measurable
  exact Complex.continuous_re.measurable.comp (hm.comp (WithLp.measurable_toLp 2 _))

def cw (i : ℕ) : CW := ⟨(O.D i).C, O.rep i 0, O.rep i 1, O.rep i 2⟩

set_option maxHeartbeats 700000 in
theorem measurable_Qf (i : ℕ) (X : Finset Blk) :
    Measurable (O.space.Qf 0 X (O.cw i) (O.gk i)) := by
  let t (p : Sm × E3 × E3) := p.2.1 - p.2.2
  let f (p : Sm × E3 × E3) := O.space.evj 0 p.2.1 p.1
  let g (p : Sm × E3 × E3) := O.space.evj 0 p.2.2 p.1
  let c (p : Sm × E3 × E3) := (O.D i).C (t p)
  let b := O.ck i
  have ht : Measurable t := measurable_snd.fst.sub measurable_snd.snd
  have hf : Measurable f := (O.space.evj_meas 0).comp (measurable_fst.prodMk measurable_snd.fst)
  have hg : Measurable g := (O.space.evj_meas 0).comp (measurable_fst.prodMk measurable_snd.snd)
  have hc : Measurable c := (sm_cont (O.J i).D.C).measurable.comp ht
  have hw (k) : Measurable fun p => O.rep i k (t p) := (O.measurable_rep i k).comp ht
  have h₁ : Measurable fun p => W33 (f p) (g p) b (c p) := by unfold W33; fun_prop
  have h₂ : Measurable fun p => W22 (f p) (g p) b (c p) := by unfold W22; fun_prop
  have h₃ : Measurable fun p => W11 (f p) (g p) b (c p) := by unfold W11; fun_prop
  have hm := ((((hw 0).const_mul 8).mul h₁).sub (((hw 1).const_mul 18).mul h₂)).sub
    (((hw 2).const_mul 24).mul h₃)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (tX X))).measurable.const_mul _

theorem measurable_K (i : ℕ) (X : Finset Blk) : Measurable (O.kReal i X) := by
  by_cases hX : IsPoly P.L 0 X
  · have hV : Measurable fun φ => ∑ x ∈ X, O.fineV i x φ :=
      Finset.measurable_fun_sum _ (fun x _ => (O.nice_fineV i x).meas)
    obtain ⟨A,hA⟩ := (O.adm i).regular X hX
    have hR : Measurable ((O.realState i).R X) := by
      have he : (O.realState i).R X = fun φ =>
          (A (restrictSmooth O.S.rg.σ O.S.rg.hσ X φ)).re := by
        rw [hA]
        rfl
      rw [he]
      exact Complex.continuous_re.measurable.comp (activity_restrictSmooth_measurable A)
    rw [O.k_eq]
    have hq : O.space.QV 0 X (O.cw i) (O.gk i) (O.μk i) =
        fun φ => O.space.Qf 0 X (O.cw i) (O.gk i) φ * Real.exp (-(∑ x ∈ X, O.fineV i x φ)) := by
      funext φ
      exact if_pos hX
    change Measurable fun φ => O.space.QV 0 X (O.cw i) (O.gk i) (O.μk i) φ + (O.realState i).R X φ
    rw [hq]
    exact ((O.measurable_Qf i X).mul hV.neg.exp).add hR
  · have he : O.kReal i X = fun _ => 0 := by
      funext φ
      exact congrArg Complex.re (stepInputK_supported (O.D i).C (O.adm i).support X hX _)
    rw [he]
    exact measurable_const

theorem measurable_P (i : ℕ) (x : Blk) (φ : Sm) :
    Measurable fun ζ => Pfun (O.fineV i) (O.fineT i) ζ x φ :=
  (((O.nice_fineV i x).meas.comp (measurable_id.add_const φ)).neg.exp).sub measurable_const

theorem full_P (i : ℕ) (ω : (O.noise i).Ω) (A : Finset (O.noise i).C) {x : Blk}
    (hx : x.lev = 0) (hA : (O.noise i).nr (liftB i x) ⊆ A) (φ : Sm) :
    Pfun (O.fineV i) (O.fineT i) (O.full i ω) x (O.scale i φ) =
      Pfun O.V O.Vt ((O.noise i).fs A ω) (liftB i x) φ := by
  have he := (O.nice_fineV i x).loc (O.full i ω + O.scale i φ)
    (O.scale i ((O.noise i).fs A ω) + O.scale i φ) (fun y hy => by
      rw [mem_singleton.mp hy, add_sub_add_right_eq_sub]
      exact O.full_p i ω A hx hA)
  rw [Pfun,Pfun,O.V_lift i hx,O.Vt_lift i hx, map_add,he]

end
end ConformalPhi4.BMS.Orbit
