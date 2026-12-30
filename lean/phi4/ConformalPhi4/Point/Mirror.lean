import ConformalPhi4.Point.Stationary

/-! 周期格保持交换前两坐标的反射。无需在环面上假定一般旋转不变性。 -/
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Limit
open Abstract (lap)
set_option maxHeartbeats 900000

def pull (A : R3 ≃ₗᵢ[ℝ] R3) : Test →L[ℝ] Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ A.toContinuousLinearEquiv

lemma pull_apply (A : R3 ≃ₗᵢ[ℝ] R3) (f : Test) (x : R3) :
    pull A f x = f (A x) := rfl

lemma pull_cs (A : R3 ≃ₗᵢ[ℝ] R3) {f : Test} (hf : HasCompactSupport f) :
    HasCompactSupport (pull A f) := hf.comp_homeomorph A.toHomeomorph

def normal : R3 := EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1
def swap12 := refl normal
def perm : Equiv.Perm (Fin 3) := Equiv.swap 0 1

lemma normal_sq : ‖normal‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq,normal,inner_sub_left,
    EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_left]
  norm_num [PiLp.single_apply]

lemma swap12_coord (x : R3) (i : Fin 3) : swap12 x i = x (perm i) := by
  rw [swap12,refl_apply,normal_sq]
  simp only [normal,inner_sub_left,EuclideanSpace.inner_single_left]
  fin_cases i <;> norm_num [perm,PiLp.single_apply,Equiv.swap_apply_def] <;> ring

lemma swap12_cell (a : ℝ) (x : R3) : swap12 x ∈ cell a ↔ x ∈ cell a := by
  simp only [cell,Set.mem_ofPred_eq,swap12_coord]
  exact ⟨fun h i => by simpa using h (perm.symm i), fun h i => h (perm i)⟩

def permGrid : DCutoff.Grid ≃ DCutoff.Grid where
  toFun z := z ∘ perm
  invFun z := z ∘ perm.symm
  left_inv z := funext fun i => by simp
  right_inv z := funext fun i => by simp

lemma swap12_shift (a : ℝ) (z : DCutoff.Grid) : swap12 (shift a z) = shift a (permGrid z) := by
  ext i
  rw [swap12_coord]
  rfl

def mirror (φ : Sm) : Sm :=
  ⟨(φ : E3 → ℝ) ∘ euclid.symm ∘ swap12 ∘ euclid,
    (sm φ).comp (euclid.symm.contDiff.comp
      (swap12.toContinuousLinearEquiv.contDiff.comp euclid.contDiff))⟩

lemma mirror_eval (φ : Sm) (x : R3) : eval (mirror φ) x = eval φ (swap12 x) := rfl

lemma mirror_meas : Measurable mirror :=
  meas_iff.mpr fun _ => ev_meas_at _

variable {D : DCutoff} {Δ g μ : ℝ} {L M n m q : ℕ} {γ : Measure Sm} {ν : Law}

lemma mirror_V (D : DCutoff) (Δ g μ a : ℝ) (φ : Sm) :
    D.V Δ g μ a (mirror φ) = D.V Δ g μ a φ := by
  classical
  unfold DCutoff.V
  rw [← integral_indicator (cell_meas a),← integral_indicator (cell_meas a)]
  conv_rhs => rw [← swap12.measurePreserving.integral_comp swap12.toHomeomorph.measurableEmbedding]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [Set.indicator,mirror_eval]; exact if_congr (swap12_cell a x).symm rfl rfl)

lemma mirror_gaussian (law : D.Gaussian Δ L M q γ) : γ.map mirror = γ := by
  have := law.1
  have := Measure.isProbabilityMeasure_map (μ := γ) mirror_meas.aemeasurable
  have h := law.2.1.comp_right euclid
  have hh : IsGaussianProcess (fun x (φ : Sm) => (φ : E3 → ℝ) x) (γ.map mirror) := by
    refine ⟨fun I => ⟨?_⟩⟩
    have hI : Measurable (fun φ : Sm => I.restrict (fun x => (φ : E3 → ℝ) x)) :=
      measurable_pi_lambda _ fun i => ev_meas_at _
    rw [Measure.map_map hI mirror_meas]
    exact ((law.2.1.comp_right (fun x => swap12 (euclid x))).hasGaussianLaw I).isGaussian_map
  refine BMS.centeredGaussianSm_ext hh h (fun x => ?_)
    (fun x => law.2.2.1 (euclid x)) (fun x y => ?_)
  · rw [integral_map mirror_meas.aemeasurable (ev_meas_at x).aestronglyMeasurable]
    exact law.2.2.1 (swap12 (euclid x))
  have hxy : Measurable (fun φ : Sm => (φ : E3 → ℝ) x * (φ : E3 → ℝ) y) :=
    (ev_meas_at x).mul (ev_meas_at y)
  rw [integral_map mirror_meas.aemeasurable hxy.aestronglyMeasurable]
  refine (law.2.2.2.1 (swap12 (euclid x)) (swap12 (euclid y))).trans
    (Eq.trans ?_ (law.2.2.2.1 (euclid x) (euclid y)).symm)
  rw [← permGrid.tsum_eq]
  refine tsum_congr fun z => ?_
  rw [← swap12_shift,← map_sub,← map_add,D.P_invariant]

theorem cut_mirror (hL : 1 ≤ L) (hg : 0 < g) (h : D.IsCut Δ g μ L n m q ν) :
    Invariant ν (pull swap12) := by
  have : IsProbabilityMeasure ν := by obtain ⟨_,_,_,_,_,_,hp,_⟩ := h; exact hp
  refine Invariant.of_lap (cut_exp hL hg h) fun f hf => ?_
  obtain ⟨γ,law⟩ := D.exists_gaussian Δ hL (n+m) q
  have hΛ : 0 < (L:ℝ)^n := pow_pos (by exact_mod_cast hL : 0 < (L:ℝ)) _
  have hm := (gibbs_integrable hL hg law μ (side L (n+m) q)
    (bareSource_BC hΛ Δ hf)).aestronglyMeasurable
  rw [← mirror_gaussian law] at hm
  unfold Abstract.lap
  rw [(cut_laplace hL hg h law (pull_cs swap12 hf)).2,(cut_laplace hL hg h law hf).2]
  congr 1
  conv_rhs => rw [← mirror_gaussian law,integral_map mirror_meas.aemeasurable hm]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  simp only [gibbs,mirror_V,bareSource_smear hΛ]
  congr 2
  conv_lhs => rw [← swap12.measurePreserving.integral_comp swap12.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have he : swap12 (swap12 x) = x := Submodule.reflection_reflection _ _
  simp only [pull_apply,he,mirror_eval,map_smul]

theorem reflection (hL : 1 ≤ L) (hg : 0 < g) (hl : D.IsLimit Δ g μ L ν) :
    Invariant ν (pull swap12) :=
  Invariant.limit hl fun h => cut_mirror hL hg h

end
end ConformalPhi4.Point
