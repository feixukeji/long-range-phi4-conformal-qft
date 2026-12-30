import ConformalPhi4.Limit.Input
import ConformalPhi4.WardCut3

/-! 在同一白噪声上同时表示周期场和全部一阶偏导。偏导只作用于
局部有限的像和，不对随机极限作形式微分。 -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Reveal Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] (G : GF V) {a : ℝ} (ha : 0 < a)

lemma linear_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (k : ι → V) :
    G.Li (∑ i ∈ s, c i • k i) =ᵐ[stdγ ℕ] fun ξ => ∑ i ∈ s, c i * G.Li (k i) ξ := by
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [G.Li_comb 0 0 (0:V) 0] with ξ h
    simpa using h
  | insert i s hi ih =>
    filter_upwards [G.Li_comb (c i) 1 (k i) (∑ j ∈ s, c j • k j),ih] with ξ h e
    simpa only [sum_insert hi,one_smul,one_mul,e] using h

def patchSet (x : E3) := (finite_images ha G.K.cpt x).choose

def gradient (ν : Fin 3) (x : E3) : V :=
  ∑ z ∈ patchSet G ha x, (G.K.D ν).k (x+DCutoff.move a z)

omit [CompleteSpace V] in
lemma pd_wrap (ν : Fin 3) (x : E3) (ξ : Xc) :
    (pd ν (wrap G ha ξ) : E3 → ℝ) x =
      ∑ z ∈ patchSet G ha x, (pd ν (G.I ξ) : E3 → ℝ) (x+DCutoff.move a z) := by
  let F := ∑ z ∈ patchSet G ha x, shf (-(DCutoff.move a z)) (G.I ξ)
  have he : (wrap G ha ξ : E3 → ℝ) =ᶠ[𝓝 x] (F : E3 → ℝ) := by
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    unfold F
    rw [Ward1.sum_ev]
    simp only [shf_apply,sub_neg_eq_add]
    exact tsum_eq_sum fun z hz => G.I_supp ((finite_images ha G.K.cpt x).choose_spec z hz y hy)
  have h : (pd ν (wrap G ha ξ) : E3 → ℝ) x = (pd ν F : E3 → ℝ) x := by
    rw [pd_apply,pd_apply,he.fderiv_eq]
  rw [h]
  simp only [F,map_sum,Ward1.sum_ev,pd_shf,shf_apply,sub_neg_eq_add]

lemma derivative_eval (ν : Fin 3) (x : E3) :
    (fun ξ => (pd ν (wrap G ha ξ) : E3 → ℝ) x) =ᵐ[stdγ ℕ] G.Li (gradient G ha ν x) := by
  let k := fun z => (G.K.D ν).k (x+DCutoff.move a z)
  have e (z) : ∀ᵐ ξ ∂stdγ ℕ, (pd ν (G.I ξ) : E3 → ℝ) (x+DCutoff.move a z) =
      G.Li (k z) ξ := G.pw_Li [ν] _
  filter_upwards [ae_all_iff.mpr e,linear_sum G (patchSet G ha x) (fun _ => 1) k] with ξ h ht
  simp only [one_smul,one_mul] at ht
  rw [pd_wrap]
  simp only [h]
  exact ht.symm

def mode (t : Option (Fin 3) × E3) (φ : Sm) :=
  t.1.elim ((φ : E3 → ℝ) t.2) fun ν => (pd ν φ : E3 → ℝ) t.2

lemma mode_meas (t : Option (Fin 3) × E3) : Measurable (mode t) := by
  rcases t with ⟨_|ν,x⟩
  · exact ev_meas_at _
  · exact (ev_meas_at _).comp (pd_meas ν)

def vector (t : Option (Fin 3) × E3) : V :=
  t.1.elim (images a G.K.k t.2) fun ν => gradient G ha ν t.2

lemma mode_eval (t : Option (Fin 3) × E3) :
    (fun ξ => mode t (wrap G ha ξ)) =ᵐ[stdγ ℕ] G.Li (vector G ha t) := by
  rcases t with ⟨_|ν,x⟩
  · exact wrap_eval G ha (euclid x)
  · exact derivative_eval G ha ν x

theorem joint_gaussian :
    IsGaussianProcess (fun t ξ => mode t (wrap G ha ξ)) (stdγ ℕ) := by
  refine ⟨fun I => ⟨isGaussian_of_map_eq_gaussianReal fun l => ?_⟩⟩
  let k := fun i : I => vector G ha i.val
  let r := fun i : I => l (Pi.single i 1)
  let v := ∑ i : I, r i • k i
  refine ⟨0, (‖v‖ ^ 2).toNNReal, ?_⟩
  have hm : Measurable (fun ξ => I.restrict (fun t => mode t (wrap G ha ξ))) :=
    measurable_pi_lambda _ fun i => (mode_meas _).comp (measurable_wrap G ha)
  rw [Measure.map_map l.continuous.measurable hm, ← G.Li_law v]
  apply Measure.map_congr
  filter_upwards [ae_all_iff.mpr (fun i : I => mode_eval G ha i.val),linear_sum G univ r k]
    with ξ hξ hv
  let u := I.restrict (fun t => mode t (wrap G ha ξ))
  change l u = G.Li (∑ i : I, r i • k i) ξ
  rw [hv,← ContinuousLinearMap.sum_comp_single ℝ (fun _ : I => ℝ) l u]
  refine sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.single_apply,
    show Pi.single i (u i) = u i • (Pi.single i 1 : I → ℝ) by
      funext j; by_cases h : j = i <;> simp [h],map_smul,smul_eq_mul,mul_comm]
  exact congrArg (r i * ·) (hξ i)

def probe (v : V) := wrap G ha (G.co v).c

omit [CompleteSpace V] in
lemma probe_value (v : V) (x : E3) :
    (probe G ha v : E3 → ℝ) x = ⟪v,images a G.K.k x⟫ := by
  obtain ⟨s,hs⟩ := finite_images ha G.K.cpt x
  have hk z (hz : z ∉ s) := hs z hz x (Metric.mem_ball_self zero_lt_one)
  change (∑' z, (G.I (G.co v).c : E3 → ℝ) (x+DCutoff.move a z)) = _
  rw [images,tsum_eq_sum hk,tsum_eq_sum (s := s) (fun z hz => G.I_supp (hk z hz)),
    inner_sum,G.I_co]
  rfl

omit [CompleteSpace V] in
lemma probe_pd (v : V) (ν : Fin 3) (x : E3) :
    (pd ν (probe G ha v) : E3 → ℝ) x = ⟪v,gradient G ha ν x⟫ := by
  rw [probe,pd_wrap,G.I_co,Kr.pd_tst,gradient,inner_sum]
  rfl

variable {γ : Measure Sm} {C : Sm}
  (he : γ = (stdγ ℕ).map (wrap G ha))
  (hc : ∀ x y, ∫ φ, (φ : E3 → ℝ) x * (φ : E3 → ℝ) y ∂γ = (C : E3 → ℝ) (x-y))

include he in
lemma mode_cov (s t : Option (Fin 3) × E3) :
    (∫ φ, mode s φ * mode t φ ∂γ) = ⟪vector G ha s,vector G ha t⟫ := by
  rw [he,integral_map (f := fun φ => mode s φ * mode t φ) (measurable_wrap G ha).aemeasurable
    ((mode_meas s).mul (mode_meas t)).aestronglyMeasurable]
  exact (integral_congr_ae ((mode_eval G ha s).mul (mode_eval G ha t))).trans
    (G.Li_integral_mul _ _)

include he hc in
lemma inner_pd (ν : Fin 3) (x y : E3) :
    ⟪gradient G ha ν x,images a G.K.k y⟫ = (pd ν C : E3 → ℝ) (x-y) := by
  have h : probe G ha (images a G.K.k y) = shf y C := by
    ext z
    rw [probe_value,real_inner_comm,shf_apply]
    exact (mode_cov G ha he (none,z) (none,y)).symm.trans (hc z y)
  rw [real_inner_comm,← probe_pd,h,pd_shf,shf_apply]

include he hc in
lemma gradient_variance (ν : Fin 3) (x : E3) :
    ⟪gradient G ha ν x,gradient G ha ν x⟫ = -(pd ν (pd ν C) : E3 → ℝ) 0 := by
  have h : probe G ha (gradient G ha ν x) = scl 1 (-1) (shf (-x) (pd ν C)) := by
    ext y
    rw [probe_value,inner_pd G ha he hc,scl_apply,shf_apply,neg_one_smul,
      sub_neg_eq_add,one_mul,show -y+x = x-y by abel]
  rw [← probe_pd,h,pd_scl,pd_shf,scl_apply,shf_apply,neg_one_smul]
  simp

include he hc in
theorem gf_of_wrap [IsProbabilityMeasure γ] : Ward1.GF γ id C := by
  refine ⟨measurable_id,⟨fun I => ⟨?_⟩⟩,?_,?_,hc,?_,?_⟩
  · have hm : Measurable (fun φ => I.restrict (fun t => mode t φ)) :=
      measurable_pi_lambda _ fun _ => mode_meas _
    change IsGaussian (γ.map (fun φ => I.restrict (fun t => mode t φ)))
    rw [he,Measure.map_map hm (measurable_wrap G ha)]
    exact ((joint_gaussian G ha).hasGaussianLaw I).isGaussian_map
  · intro x
    simp only [id_eq]
    rw [he,integral_map (measurable_wrap G ha).aemeasurable (ev_meas_at x).aestronglyMeasurable]
    exact (integral_congr_ae (mode_eval G ha (none,x))).trans (G.Li_mean _)
  · intro ν x
    simp only [id_eq]
    rw [he,integral_map (f := fun φ => (pd ν φ : E3 → ℝ) x) (measurable_wrap G ha).aemeasurable
      ((ev_meas_at x).comp (pd_meas ν)).aestronglyMeasurable]
    exact (integral_congr_ae (derivative_eval G ha ν x)).trans (G.Li_mean _)
  · intro ν x y
    exact (mode_cov G ha he (some ν,x) (none,y)).trans (inner_pd G ha he hc ν x y)
  · let b := fun ν => |(pd ν (pd ν C) : E3 → ℝ) 0|
    refine ⟨∑ ν, b ν,fun ν x => ?_⟩
    simp only [sq]
    exact (mode_cov G ha he (some ν,x) (some ν,x)).le.trans
      ((gradient_variance G ha he hc ν x).le.trans
        ((neg_le_abs _).trans (single_le_sum (f := b) (fun _ _ => abs_nonneg _) (mem_univ ν))))

theorem gaussian_GF {D : DCutoff} {Δ : ℝ} {L M q : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ)
    (law : D.Gaussian Δ L M q γ) :
    ∃ C : Sm, (∀ x, (C : E3 → ℝ) x =
      ∑' z : DCutoff.Grid, D.P Δ ((L:ℝ)^M)⁻¹ 1 (euclid x + shift (side L M q) z)) ∧
      Ward1.GF γ id C := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hp := zero_lt_one.trans_le hl
  have hs : 0 < ((L:ℝ)^M)⁻¹ := by positivity
  have ht := inv_le_one_of_one_le₀ (one_le_pow₀ hl (n := M))
  have ha := Volume.side_positive hL M q
  let φ := D.shellIntegral hd hs.le
  have hf : Cs φ := by
    refine HasCompactSupport.intro (isCompact_closedBall 0 (1 / ((L:ℝ)^M)⁻¹)) fun x hx => ?_
    rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx
    rw [show (φ:E3 → ℝ) x = D.P Δ ((L:ℝ)^M)⁻¹ 1 (euclid x) from D.shell_value hd hs.le ht x]
    apply D.P_support _ _ hs.le ht
    rw [mul_comm,← div_le_iff₀ hs]
    exact hx.le.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun i => PiLp.norm_apply_le (euclid x) i)
  let C : Sm := ⟨_,images_smooth ha φ hf⟩
  have hv (x) : (C : E3 → ℝ) x =
      ∑' z : DCutoff.Grid, D.P Δ ((L:ℝ)^M)⁻¹ 1 (euclid x + shift (side L M q) z) :=
    tsum_congr fun z => D.shell_value hd hs.le ht (x+DCutoff.move _ z)
  obtain ⟨K,hK⟩ := D.exists_patch_kernel Δ hs (side L M q)
  have : SecondCountableTopology WhiteSpace := Lp.SecondCountableTopology
  obtain ⟨b,hb⟩ := ex_frame WhiteSpace
  let W : GF WhiteSpace := ⟨b,hb,K⟩
  have e : γ = (stdγ ℕ).map (wrap W ha) := by
    refine law.unique (gaussian_of_images W ha rfl (fun x y => ?_))
    refine (tsum_congr fun z => ?_).trans (D.strip_pair Δ ha hs ht x y)
    exact hK (x+shift _ z) (y+shift _ z)
  have := law.1
  refine ⟨C,hv,gf_of_wrap W ha e ?_⟩
  intro x y
  rw [hv,map_sub]
  exact law.2.2.2.1 (euclid x) (euclid y)

end
end ConformalPhi4.Limit
