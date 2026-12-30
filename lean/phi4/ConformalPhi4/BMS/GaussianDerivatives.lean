import ConformalPhi4.WardSourceLaw
import ConformalPhi4.RieszU
import ConformalPhi4.PotBd
import Mathlib.Analysis.Calculus.Taylor

/-! 由场值的有限维分布识别各阶偏导过程。差商在样本上逐点收敛；
其方差由协方差核的二阶中心差分收敛得到。 -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace ConformalPhi4.BMS.GaussianSquare
open Flow Flow.FC
noncomputable section
set_option maxHeartbeats 700000

variable {P : Measure Sm} {T : Sm → Sm} {G : Sm}

/-- 每个有限线性组合的律及方差，允许点有重复。 -/
def Stationary (P : Measure Sm) (T : Sm → Sm) (G : Sm) : Prop :=
  ∀ (ι : Type) [Fintype ι] (x : ι → E3) (c : ι → ℝ),
    let Y := fun ζ => ∑ i, c i * (T ζ : E3 → ℝ) (x i)
    HasGaussianLaw Y P ∧ (∫ ζ, Y ζ ∂P) = 0 ∧
      (∫ ζ, (Y ζ)^2 ∂P) = ∑ i, ∑ j, c i * c j * (G : E3 → ℝ) (x i - x j)

theorem stationary_id {K ε : ℝ} {σ L : ℕ} {D : CovarianceData K σ L ε}
    (M : FluctuationLaw D) : Stationary M.P id D.Γ := by
  intro ι _ x c Y
  have h (i) := (M.gaussian.hasGaussianLaw_eval (x i)).memLp_two.const_mul (c i)
  refine ⟨((M.gaussian.comp_right x).smul c).hasGaussianLaw_fun_sum,?_,?_⟩
  · simp only [Y,id_eq]
    rw [integral_finsetSum _ fun i _ => (M.gaussian.hasGaussianLaw_eval (x i)).integrable.const_mul (c i)]
    exact sum_eq_zero fun i _ => by rw [integral_const_mul,M.centered,mul_zero]
  · have hi (i j) : Integrable (fun ζ : Sm =>
        c i * (ζ : E3 → ℝ) (x i) * (c j * (ζ : E3 → ℝ) (x j))) M.P :=
      (h i).integrable_mul (h j)
    simp only [Y,id_eq,pow_two,sum_mul]
    simp only [mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi i j]
    refine sum_congr rfl fun j _ => ?_
    rw [← M.covariance, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_mul_mul_comm _ _ _ _)

private theorem limit [IsProbabilityMeasure P] {Y : ℕ → Sm → ℝ} {X : Sm → ℝ} {b : ℝ}
    (hm : ∀ n, Measurable (Y n)) (hg : ∀ n, HasGaussianLaw (Y n) P)
    (hz : ∀ n, ∫ ζ, Y n ζ ∂P = 0)
    (hv : Tendsto (fun n => ∫ ζ, (Y n ζ)^2 ∂P) atTop (𝓝 b))
    (ht : ∀ ζ, Tendsto (fun n => Y n ζ) atTop (𝓝 (X ζ))) :
    HasGaussianLaw X P ∧ (∫ ζ, X ζ ∂P) = 0 ∧ (∫ ζ, (X ζ)^2 ∂P) = b := by
  have hb : 0 ≤ b := ge_of_tendsto hv (Eventually.of_forall fun n =>
    integral_nonneg fun _ => sq_nonneg _)
  have hX : Measurable X := measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr ht)
  have := Measure.isProbabilityMeasure_map (μ := P) hX.aemeasurable
  have he : P.map X = gaussianReal 0 b.toNNReal := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    let z := fun x : ℝ => Complex.exp ((t:ℂ) * x * Complex.I)
    have hc : Continuous z := by unfold z; fun_prop
    have bound (x) : ‖z x‖ ≤ 1 := by
      unfold z
      rw [← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
    have hd : Tendsto (fun n => ∫ ζ, z (Y n ζ) ∂P) atTop (𝓝 (∫ ζ, z (X ζ) ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
        (fun n => (hc.measurable.comp (hm n)).aestronglyMeasurable)
        (integrable_const _) (fun n => ae_of_all _ fun ζ => bound _)
        (ae_of_all _ fun ζ => (hc.tendsto _).comp (ht ζ))
    let F := fun u : ℝ => charFun (gaussianReal 0 u.toNNReal) t
    have hf : Continuous F := by
      unfold F
      simp_rw [charFun_gaussianReal]
      fun_prop
    have eq (n) : F (∫ ζ, (Y n ζ)^2 ∂P) = ∫ ζ, z (Y n ζ) ∂P := by
      have h := (hg n).map_eq_gaussianReal
      rw [variance_eq_integral (hm n).aemeasurable,hz] at h
      simp only [sub_zero] at h
      unfold F
      rw [← h,charFun_apply_real,integral_map (hm _).aemeasurable (by fun_prop)]
    rw [charFun_apply_real,integral_map hX.aemeasurable (by fun_prop)]
    exact tendsto_nhds_unique hd (((hf.tendsto b).comp hv).congr eq)
  have h₀ : (∫ x, x ∂P.map X) = 0 := by rw [he,integral_id_gaussianReal]
  rw [integral_map hX.aemeasurable (by fun_prop)] at h₀
  refine ⟨⟨by rw [he]; infer_instance⟩,h₀,?_⟩
  have h : Var[X;P] = b := by
    rw [← variance_id_map hX.aemeasurable,he,variance_id_gaussianReal,Real.coe_toNNReal _ hb]
  simpa only [variance_eq_integral hX.aemeasurable,h₀,sub_zero] using h

private def line (i : Fin 3) (F : Sm) (x : E3) (t : ℝ) :=
  (F : E3 → ℝ) (x + t • Pi.single i 1)

private lemma line_deriv (i : Fin 3) (F : Sm) (x : E3) (t : ℝ) :
    HasDerivAt (line i F x) (line i (pd i F) x t) t := by
  have h := ((hasDerivAt_id' t).smul_const (Pi.single i (1 : ℝ) : E3)).const_add x
  rw [one_smul] at h
  exact (sm_diff F _).hasFDerivAt.comp_hasDerivAt t h

private theorem second (i : Fin 3) (G : Sm) (x : E3) :
    Tendsto (fun t : ℝ => (2 * (G : E3 → ℝ) x - line i G x t - line i G x (-t)) / t^2)
      (𝓝[≠] 0) (𝓝 (-(pd i (pd i G) : E3 → ℝ) x)) := by
  let f := line i G x
  have hc : ContDiff ℝ 2 f := ((sm G).comp
    (contDiff_const.add ((contDiff_id : ContDiff ℝ _ (id : ℝ → ℝ)).smul
      (contDiff_const (c := (Pi.single i (1:ℝ) : E3)))))).of_le
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hd : deriv f = line i (pd i G) x := funext fun t => (line_deriv i G x t).deriv
  have hd₂ : iteratedDeriv 2 f 0 = (pd i (pd i G) : E3 → ℝ) x := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,hd,(line_deriv _ _ _ _).deriv]
    simp [line]
  have hp : ∀ t, taylorWithinEval f 2 Set.univ 0 t =
      f 0 + t * deriv f 0 + t^2 / 2 * (pd i (pd i G) : E3 → ℝ) x := by
    intro t
    rw [taylorWithinEval_succ,taylorWithinEval_succ,taylor_within_zero_eval]
    simp only [iteratedDerivWithin_univ,hd₂,smul_eq_mul,sub_zero]
    norm_num
    simp [div_eq_inv_mul]
  have h := Real.taylor_tendsto (n := 2) convex_univ (Set.mem_univ 0) hc.contDiffOn
  simp only [nhdsWithin_univ,hp,sub_zero] at h
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝 0) :=
    by simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ)
      (a := (0:ℝ)))).neg
  have hh := ((h.mono_left nhdsWithin_le_nhds).add (h.comp hn)).neg.sub_const
    ((pd i (pd i G) : E3 → ℝ) x)
  rw [add_zero,neg_zero,zero_sub] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  dsimp only [Function.comp_apply]
  rw [show f 0 = (G : E3 → ℝ) x by simp [f,line]]
  unfold f
  field_simp
  ring

private def quotient (i : Fin 3) (F : Sm) (t : ℝ) (x : E3) :=
  t⁻¹ * (line i F x t - (F : E3 → ℝ) x)

private lemma quotient_tendsto (i : Fin 3) (F : Sm) (x : E3) :
    Tendsto (fun t => quotient i F t x) (𝓝[≠] 0) (𝓝 ((pd i F : E3 → ℝ) x)) := by
  simpa only [quotient,line,zero_add,zero_smul,add_zero,smul_eq_mul] using
    (line_deriv i F x 0).tendsto_slope_zero

private lemma quotient_law (h : Stationary P T G) (i : Fin 3) (t : ℝ)
    {ι : Type} [Fintype ι] (x : ι → E3) (c : ι → ℝ) :
    let Y := fun ζ => ∑ u, c u * quotient i (T ζ) t (x u)
    HasGaussianLaw Y P ∧ (∫ ζ, Y ζ ∂P) = 0 ∧
      (∫ ζ, (Y ζ)^2 ∂P) = ∑ u, ∑ v, c u * c v *
        ((2 * (G : E3 → ℝ) (x u - x v) - line i G (x u - x v) t -
          line i G (x u - x v) (-t)) / t^2) := by
  intro Y
  let d := t • (Pi.single i (1:ℝ) : E3)
  let z (p : ι × Bool) := if p.2 then x p.1 + d else x p.1
  let r (p : ι × Bool) := if p.2 then c p.1 * t⁻¹ else -(c p.1 * t⁻¹)
  have he : Y = fun ζ => ∑ p, r p * (T ζ : E3 → ℝ) (z p) := by
    funext ζ
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    simp [quotient,line,z,r,d]
    ring
  rw [he]
  obtain ⟨hg,hz,hv⟩ := h _ z r
  refine ⟨hg,hz,hv.trans ?_⟩
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  simp only [Fintype.sum_bool,Fintype.sum_prod_type,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  simp only [z,r,ite_true,Bool.false_eq_true,ite_false,line,neg_smul,← sub_eq_add_neg]
  rw [show x u + d - (x v + d) = x u - x v by abel,
      show x u + d - x v = x u - x v + d by abel,
      show x u - (x v + d) = x u - x v - d by abel]
  unfold d
  simp only [div_eq_mul_inv]
  ring

theorem Stationary.pd [IsProbabilityMeasure P] (h : Stationary P T G) (hm : Measurable T)
    (i : Fin 3) : Stationary P (fun ζ => pd i (T ζ)) (-(pd i (pd i G))) := by
  intro ι _ x c Y
  let t := fun n : ℕ => 1 / ((n:ℝ)+1)
  have ht : Tendsto t atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (show 0 < t n by unfold t; positivity).ne'⟩
  let Z := fun n ζ => ∑ u, c u * quotient i (T ζ) (t n) (x u)
  have hl := fun n => quotient_law h i (t n) x c
  refine limit (Y := Z) ?_ (fun n => (hl n).1) (fun n => (hl n).2.1) ?_ ?_
  · intro n
    refine Finset.measurable_sum _ fun u _ => Measurable.const_mul ?_ _
    exact (((ev_meas_at _).comp hm).sub ((ev_meas_at _).comp hm)).const_mul _
  · simp_rw [show ∀ n, (∫ ζ, Z n ζ ^ 2 ∂P) = _ from fun n => (hl n).2.2]
    refine tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ => ?_
    exact tendsto_const_nhds.mul ((second i G (x u - x v)).comp ht)
  · intro ζ
    exact tendsto_finsetSum _ fun u _ =>
      tendsto_const_nhds.mul ((quotient_tendsto i (T ζ) (x u)).comp ht)

private theorem stationary_word [IsProbabilityMeasure P] (h : Stationary P id G)
    (l : List (Fin 3)) :
    Stationary P (pw l) ((-1 : ℝ)^l.length • pw l (pw l G)) := by
  induction l with
  | nil =>
    rw [List.length_nil,pow_zero,one_smul,pw_nil,pw_nil]
    exact h
  | cons i l ih =>
    have he : Stationary P (fun ζ => pd i (pw l ζ))
        (-(pd i (pd i ((-1 : ℝ)^l.length • pw l (pw l G))))) := ih.pd (pw_meas l) i
    rw [List.length_cons,pow_succ',mul_smul,neg_one_smul,pw_cons,pw_cons,← pd_pw]
    simp only [map_smul] at he
    exact he

private theorem pa_twice (a : MultiIndex) : pa a * pa a = pa (a+a) := by
  have hc (i j : Fin 3) : Commute (pd i : Module.End ℝ Sm) (pd j) :=
    LinearMap.ext (pd_comm i j)
  have h (i j : Fin 3) := (hc i j).pow_pow (a i) (a j)
  simp only [pa,Pi.add_apply,← two_mul, Nat.mul_comm 2, pow_mul]
  rw [← sq, ((h 0 2).mul_left (h 1 2)).mul_pow,(h 0 1).mul_pow]

theorem stationary_pa {K ε : ℝ} {σ L : ℕ} {D : CovarianceData K σ L ε}
    (M : FluctuationLaw D) (a : MultiIndex) :
    Stationary M.P (pa a) ((-1 : ℝ)^order a • pa (a+a) D.Γ) := by
  have := M.probability
  have he : pa a = pw (wd a) := LinearMap.ext (pa_wd a)
  rw [← pa_twice,Module.End.mul_apply,he]
  rw [show order a = (wd a).length from (wd_len a).symm]
  exact stationary_word (stationary_id M) (wd a)

end
end ConformalPhi4.BMS.GaussianSquare
