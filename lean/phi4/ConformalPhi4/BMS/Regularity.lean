import ConformalPhi4.BMS.Local
import ConformalPhi4.BMS.FluctuationTerm
import ConformalPhi4.WardMirrorLine
import ConformalPhi4.WardRealStep
import ConformalPhi4.WardFieldParity
import ConformalPhi4.WardBulkShift
import ConformalPhi4.Volume.PeriodExtract
import ConformalPhi4.BMSRealKernels

/-! 附录 A，B12。具体一步映射的活动度、对称性及实值保持。

用相容族的占据集统一控制乘积，逐方向交换积分与导数，以支配收敛证明
最高阶的 `sharp` 连续性。对称性部分直接在 `finiteStep` 的有限和上换元：
空间平移在两层分别使用 `L t` 和 `t`，反射时混合抽取系数及对应偏导同时变号。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.BMS.Order
open Flow Flow.FC Tiling Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option Elab.async false
namespace StepReg

variable {n σ L : ℕ} {hσ : 2 ≤ σ} {X Y Z : Finset Blk} {l : Blk}
  {K₁ K₀ Kᵥ Cₗ A κ κ' c γK ε gbar p η δ : ℝ}
  {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D} {u : StepInput σ hσ}
  {g m : ℂ} {hL : Odd L}
local notation "V" => Field σ hσ X
local notation "q" => directionNorm σ hσ X

/-! 任意有限阶的活动度代数。`UniformJets` 的各阶参数允许在最高阶直接用
方向单位球上的一致连续性，不要求多一阶可微性。 -/

def Reg (n : ℕ) (f : V → ℂ) : Prop := ∃ K : Activity n σ hσ X, K.toFun = f

namespace Reg
variable {f r : Field σ hσ X → ℂ}

lemma smooth (hf : Reg n f) : ContDiff ℝ n f := by
  obtain ⟨K,rfl⟩ := hf
  exact K.smooth

lemma uniform (hf : Reg n f) : UniformJets q n (fun _ : Unit => f) := by
  obtain ⟨K,rfl⟩ := hf
  refine ⟨fun _ => K.smooth, fun j hj => ⟨fun x => ?_,fun x ε he => ?_⟩⟩
  · refine ⟨(sharp q (iteratedFDeriv ℝ j K x)).toReal, ENNReal.toReal_nonneg,fun v => ?_⟩
    exact (ENNReal.ofReal_le_iff_le_toReal (K.finiteSharp j hj x)).mp
      (sharp_eval_le _ _ (fun i => (v.2 i).property))
  · have h := ENNReal.tendsto_nhds_zero.mp (K.continuousSharp j hj x)
      _ (ENNReal.ofReal_pos.mpr he)
    filter_upwards [h] with y hy v
    exact (ENNReal.ofReal_le_ofReal_iff he.le).mp
      ((sharp_eval_le _ _ (fun i => (v.2 i).property)).trans hy)

lemma of_uniform (hf : UniformJets q n (fun _ : Unit => f)) : Reg n f := by
  refine ⟨⟨f,hf.smooth (),?_,?_⟩,rfl⟩
  · intro j hj x
    obtain ⟨b,_,hb⟩ := (hf.tests j hj).bd x
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (iSup_le fun v => ENNReal.ofReal_le_ofReal (hb ((),v)))
  · intro j hj x
    refine ENNReal.tendsto_nhds_zero.mpr fun ε he => ?_
    obtain ⟨d,_,hd,hde⟩ := ENNReal.lt_iff_exists_real_btwn.mp he
    filter_upwards [(hf.tests j hj).cont x d (ENNReal.ofReal_pos.mp hd)] with y hy
    exact (iSup_le fun v => ENNReal.ofReal_le_ofReal (hy ((),v))).trans hde.le

lemma const (a : ℂ) : Reg n (fun _ : V => a) := by
  refine of_uniform ⟨fun _ => contDiff_const,fun j _ => ?_⟩
  cases j with
  | zero =>
    refine ⟨fun _ => ⟨‖a‖,norm_nonneg _,fun _ => ?_⟩,fun _ ε he =>
      Eventually.of_forall fun _ _ => ?_⟩
    · simp [tested]
    · simp [tested,he.le]
  | succ j =>
    refine ⟨fun _ => ⟨0,le_rfl,fun _ => ?_⟩,fun _ ε he =>
      Eventually.of_forall fun _ _ => ?_⟩
    · simp [tested,iteratedFDeriv_const_of_ne]
    · simp [tested,iteratedFDeriv_const_of_ne,he.le]

lemma mul (hf : Reg n f) (hr : Reg n r) : Reg n (fun x => f x * r x) :=
  of_uniform (hf.uniform.mul hr.uniform)
lemma add (hf : Reg n f) (hr : Reg n r) : Reg n (fun x => f x + r x) :=
  of_uniform (hf.uniform.add hr.uniform)
lemma neg (hf : Reg n f) : Reg n (fun x => -f x) := by
  simpa only [neg_one_mul] using (const (-1)).mul hf
lemma sub (hf : Reg n f) (hr : Reg n r) : Reg n (fun x => f x - r x) := by
  simpa only [sub_eq_add_neg] using hf.add hr.neg
lemma exp (hf : Reg n f) : Reg n (fun x => Complex.exp (f x)) :=
  of_uniform hf.uniform.singleton_exp
lemma shift (hf : Reg n f) (ζ : V) : Reg n (fun x => f (ζ+x)) := by
  obtain ⟨K,rfl⟩ := hf
  refine ⟨⟨fun x => K (ζ+x),K.smooth.comp (contDiff_const.add contDiff_id),?_,?_⟩,rfl⟩
  · intro j hj x
    rw [iteratedFDeriv_comp_add_left]
    exact K.finiteSharp j hj _
  · intro j hj x
    simp only [iteratedFDeriv_comp_add_left]
    exact (K.continuousSharp j hj _).comp (continuous_const.add continuous_id |>.tendsto x)

lemma prod {ι : Type*} {F : ι → V → ℂ} (s : Finset ι) (h : ∀ i ∈ s, Reg n (F i)) :
    Reg n (fun x => ∏ i ∈ s, F i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h _ (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

lemma sum {ι : Type*} {F : ι → V → ℂ} (s : Finset ι) (h : ∀ i ∈ s, Reg n (F i)) :
    Reg n (fun x => ∑ i ∈ s, F i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma pull {f : Field σ hσ Y → ℂ} (hf : Reg n f) (A : V →L[ℝ] Field σ hσ Y)
    (ha : ∀ v, q v ≤ 1 → directionNorm σ hσ Y (A v) ≤ 1) : Reg n (f ∘ A) := by
  refine of_uniform ⟨fun _ => hf.smooth.comp A.contDiff,fun j hj => ?_⟩
  let z := fun v : Unit × (Fin j → Dir q) =>
    ((),fun i => (⟨A (v.2 i).val,ha _ (v.2 i).property⟩ : Dir (directionNorm σ hσ Y)))
  have he : tested q j (fun _ : Unit => f ∘ A) =
      fun v x => tested (directionNorm σ hσ Y) j (fun _ : Unit => f) (z v) (A x) := by
    funext v x
    unfold tested
    rw [A.iteratedFDeriv_comp_right hf.smooth x (by exact_mod_cast hj)]; rfl
  rw [he]
  have h := (hf.uniform.tests j hj).reindex z
  exact ⟨fun x => h.bd (A x),fun x ε hε => (A.continuous.tendsto x).eventually (h.cont (A x) ε hε)⟩

lemma restrict (hf : Reg n f) (hi : X ⊆ Z) :
    Reg n (fun v : Field σ hσ Z => f (restrictField hi v)) :=
  hf.pull ⟨_,continuous_restrictField hi⟩ fun v hv => (direction_restrictField hi v).trans hv

lemma shrink (hf : Reg n f) (ho : Odd L) {d : ℝ} (hd : 0 ≤ d)
    (hi : ∀ x ∈ X, up (L := L) x ∈ Z) :
    Reg n (fun v : Field σ hσ Z => f (shrinkField ho d hi v)) :=
  hf.pull ⟨_,continuous_shrinkField ho hi d⟩ fun v hv =>
    (direction_shrinkField ho hi _ v).trans (mul_le_one₀
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ho.pos) (neg_nonpos.mpr hd))
      (apply_nonneg _ _) hv)

end Reg

/-! 积分只需固定方向值可测。如果一致界失效，逐个基点选择违反该界的方向，
对这些方向上的差作支配收敛，避免在多线性算子空间选择可测代表。 -/

open private Order.sharp_from_jet from ConformalPhi4.BMS.TaylorAverage

section Average
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → Field σ hσ X → ℂ} {h : ℝ}

lemma average (T : TraceBound σ hσ X) (hh : 0 < h) (hF : ∀ ω, Reg n (F ω))
    (hm : ∀ x, AEStronglyMeasurable (fun ω => F ω x) μ)
    (hd : ∀ x, ∃ s ∈ 𝓝 x, ∃ b : Ω → ℝ, Integrable b μ ∧ (∀ ω, 0 ≤ b ω) ∧
       ∀ ω, ∀ y ∈ s, fieldJet n h (F ω) y ≤ ENNReal.ofReal (b ω)) :
    Reg n (fun x => ∫ ω, F ω x ∂μ) := by
  have J := Fluct.weak_of_jet T hh (fun ω => (hF ω).smooth) hm hd
  refine Reg.of_uniform ⟨fun _ => J.contDiff,fun j hj => ⟨fun x => ?_,fun x ε he => ?_⟩⟩
  · obtain ⟨s,hs,b,hb,hb₀,hb'⟩ := hd x
    let r := (h^j / (j.factorial:ℝ))⁻¹
    have hr : 0 ≤ r := by unfold r; positivity
    refine ⟨∫ ω, r*b ω ∂μ,integral_nonneg (fun ω => mul_nonneg hr (hb₀ ω)),fun v => ?_⟩
    unfold tested
    rw [J.interchange hj]
    refine norm_integral_le_of_norm_le (hb.const_mul r) (ae_of_all _ fun ω => ?_)
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr (hb₀ ω))).mp
      ((sharp_eval_le _ _ (fun i => (v.2 i).property)).trans
        (Order.sharp_from_jet hh hj (hb' ω x (mem_of_mem_nhds hs))))
  · obtain ⟨s,hs,b,hb,hb₀,hb'⟩ := hd x
    let r := (h^j / (j.factorial:ℝ))⁻¹
    have hr : 0 ≤ r := by unfold r; positivity
    let A := fun y (v : Fin j → Dir q) =>
      iteratedFDeriv ℝ j (fun z => ∫ ω, F ω z ∂μ) y (fun i => (v i).val)
    choose v hv using show ∀ y, ∃ v, (∀ w, ‖A y w - A x w‖ ≤ ε) ∨ ε < ‖A y v - A x v‖ from by
      intro y
      by_cases h : ∀ w, ‖A y w - A x w‖ ≤ ε
      · exact ⟨fun _ => ⟨0,by simp⟩,Or.inl h⟩
      · push Not at h
        exact ⟨h.choose,Or.inr h.choose_spec⟩
    let G := fun y ω => iteratedFDeriv ℝ j (F ω) y (fun i => (v y i).val) -
      iteratedFDeriv ℝ j (F ω) x (fun i => (v y i).val)
    have hi : Tendsto (fun y => ∫ ω, G y ω ∂μ) (𝓝 x) (𝓝 0) := by
      rw [← integral_zero Ω ℂ (μ := μ)]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun ω => r*b ω+r*b ω) (Eventually.of_forall fun y =>
          ((J.int_eval hj y _).sub (J.int_eval hj x _)).aestronglyMeasurable)
        ?_ ((hb.const_mul r).add (hb.const_mul r)) ?_
      · filter_upwards [hs] with y hy
        refine ae_of_all _ fun ω => ?_
        have h (z) (hz : z ∈ s) : ‖iteratedFDeriv ℝ j (F ω) z (fun i => (v y i).val)‖ ≤ r*b ω :=
          (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr (hb₀ ω))).mp
            ((sharp_eval_le _ _ (fun i => (v y i).property)).trans (Order.sharp_from_jet hh hj (hb' ω z hz)))
        exact (norm_sub_le _ _).trans (add_le_add (h y hy) (h x (mem_of_mem_nhds hs)))
      · refine ae_of_all _ fun ω => tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        rw [Metric.tendsto_nhds]
        intro d hd
        filter_upwards [((hF ω).uniform.tests j hj).cont x _ (half_pos hd)] with y hy
        rw [dist_zero_right,norm_norm]
        exact (hy ((),v y)).trans_lt (half_lt_self hd)
    filter_upwards [hi.eventually (Metric.ball_mem_nhds _ he)] with y hy w
    rw [dist_zero_right] at hy
    rcases hv y with hw | hw
    · exact hw w.2
    · have eq : A y (v y) - A x (v y) = ∫ ω, G y ω ∂μ := by
        unfold A G
        rw [J.interchange hj,J.interchange hj,integral_sub (J.int_eval hj _ _) (J.int_eval hj _ _)]
      exact (not_lt_of_ge hy.le (eq ▸ hw)).elim
end Average

/-! 对局部多项式先在 L∞ 中作用，再积分。系数只需在相应积分域有界。 -/
section Polynomials
open QEstimate
local notation "ν" => Measure.restrict (volume : Measure E3) (cb l)

lemma poly_integral (n : ℕ) (T : TraceBound σ hσ X) (l : Blk) (f : V → E3 → ℂ)
    (B : ℝ) (a k : ℕ)
    (hp : ∀ s : Scale V, s.q = q → B ≤ s.A → Poly (volume.restrict (cb l)) s a k f) :
    Reg n (fun x => ∫ y in cb l, f x y) := by
  refine activity_of_jets n T _ (fun R hR => ?_)
  let C := max B (max 2 (2^(n+1):ℝ))
  refine ⟨(∫ _ : E3 in cb l, ‖(1:ℂ)‖) * (C^a*R^k),fun φ hφ => ?_⟩
  let s : Scale V := ⟨q,φ,R,n+1,C,(R:ℝ),(le_max_left ..).trans (le_max_right ..),
    (le_max_right ..).trans (le_max_right ..),hR,hφ,le_rfl⟩
  have hi := (hp s rfl (le_max_left ..)).integrate (integrable_const (1:ℂ))
  simp only [one_mul] at hi
  exact hi

lemma trace_poly (T : TraceBound σ hσ X) {s : Scale V} (hs : s.q = q)
    (x : X) (a : {a // a ∈ mi 2}) (u : E3 → E3) (hu : Continuous u)
    (he : ∀ y ∈ cb l, u y ∈ cube x.val.pos) :
    Poly ν s 1 1 (fun φ y => (fieldTrace φ x a (u y) : ℂ)) := by
  refine Poly.linear (by rw [hs]; exact T) ?_ ?_ ?_ ?_
  · intro φ
    exact (Complex.continuous_ofReal.comp_continuousOn
      (((fieldHasTraces φ).1 x a).1.comp hu.continuousOn he)).aestronglyMeasurable (cb_meas l)
  · intro φ ψ
    filter_upwards [ae_restrict_mem (cb_meas l)] with y hy
    simp only [Pi.add_apply,trace_sum φ ψ x a (he y hy),Complex.ofReal_add]
  · intro d φ
    filter_upwards [ae_restrict_mem (cb_meas l)] with y hy
    simp only [Pi.smul_apply,trace_scale d φ x a (he y hy),Complex.ofReal_mul,Complex.real_smul]
  · intro φ
    filter_upwards [ae_restrict_mem (cb_meas l)] with y hy
    rw [hs,Complex.norm_real,Real.norm_eq_abs]
    exact (trace_le_direction φ x a (he y hy)).trans
      (le_mul_of_one_le_left (apply_nonneg _ _) (one_le_two.trans s.two))

lemma potential_reg (n : ℕ) (T : TraceBound σ hσ X) (g m : ℂ) (b : ℝ) :
    Reg n (potential (hσ := hσ) (X := X) Set.univ g m b) := by
  unfold potential
  simp only [Set.univ_inter]
  refine Reg.sum _ fun x _ => poly_integral n T x.val _
    (‖g‖ + ‖m‖ + ‖(6:ℂ)*b‖ + ‖(3:ℂ)*(b:ℂ)^2‖ + ‖(b:ℂ)‖) 50 4 ?_
  intro s hs hB
  have U := trace_poly T hs (l := x.val) x (zeroIndex 2) id continuous_id (fun _ hy => cb_sub_cube hy)
  have hg := Poly.scalar (μ := volume.restrict (cb x.val)) (s := s) g
    (by linarith [norm_nonneg m,norm_nonneg ((6:ℂ)*b),norm_nonneg ((3:ℂ)*(b:ℂ)^2),norm_nonneg (b:ℂ)])
  have hm := Poly.scalar (μ := volume.restrict (cb x.val)) (s := s) m (by
    linarith [norm_nonneg g,norm_nonneg ((6:ℂ)*b),norm_nonneg ((3:ℂ)*(b:ℂ)^2),norm_nonneg (b:ℂ)])
  have h₆ := Poly.scalar (μ := volume.restrict (cb x.val)) (s := s) ((6:ℂ)*b) (by
    linarith [norm_nonneg g,norm_nonneg m,norm_nonneg ((3:ℂ)*(b:ℂ)^2),norm_nonneg (b:ℂ)])
  have h₃ := Poly.scalar (μ := volume.restrict (cb x.val)) (s := s) ((3:ℂ)*(b:ℂ)^2) (by
    linarith [norm_nonneg g,norm_nonneg m,norm_nonneg ((6:ℂ)*b),norm_nonneg (b:ℂ)])
  have hb := Poly.scalar (μ := volume.restrict (cb x.val)) (s := s) (b:ℂ) (by
    linarith [norm_nonneg g,norm_nonneg m,norm_nonneg ((6:ℂ)*b),norm_nonneg ((3:ℂ)*(b:ℂ)^2)])
  have W := ((U.pow 4).sub (h₆.mul (U.pow 2))).add h₃
  simp only [wick4,wick2,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_pow]
  exact ((hg.mul W).add (hm.mul ((U.pow 2).sub hb))).mono (by decide) (by decide)

lemma extractQ_reg (n : ℕ) (T : TraceBound σ hσ {l}) (D : CovarianceData K₁ σ L ε)
    (hL : 0 < L) (g : ℂ) (W : Finset Blk) :
    Reg n (extractQ (hσ := hσ) (l := l) L (scalingDimension ε) D.cov g W) := by
  let b := (D.cov.Cp 0 : ℂ)
  let C (j : ℕ) := ∫ z, ‖covariancePower L (scalingDimension ε) D.cov j z‖
  let B := max 48 (max ‖6*b‖ (max ‖3*b^2‖ (max ‖b‖ (max (C 2) (max (C 3) (C 4))))))
  unfold extractQ
  refine (Reg.const (g^2)).mul (poly_integral n T l _ B 50 4 ?_)
  intro s hs hB
  simp only [B,max_le_iff] at hB
  obtain ⟨h48,h6,h3,hb,h₂,h₃,h₄⟩ := hB
  have hc (j : ℕ) (hj : C j ≤ s.A) : Poly ν s 1 0
      (fun _ y => (covarianceSection L (scalingDimension ε) D.cov j W y : ℂ)) := by
    apply Poly.fixed (Complex.continuous_ofReal.measurable.comp
      (covarianceSection_measurable D j W)).aestronglyMeasurable
    exact Eventually.of_forall fun y => (Complex.norm_real _).trans_le
      ((covarianceSection_bound D hL j W y).trans hj)
  have U := trace_poly T hs (l := l) ⟨l,mem_singleton_self _⟩ (zeroIndex 2)
    id continuous_id (fun _ hy => cb_sub_cube hy)
  have k (a : ℂ) (ha : ‖a‖ ≤ s.A) := Poly.scalar (μ := ν) (s := s) a ha
  have U₄ := ((U.pow 4).sub ((k _ h6).mul (U.pow 2))).add (k _ h3)
  have U₂ := (U.pow 2).sub (k _ hb)
  have M (a : ℂ) (ha : ‖a‖ ≤ 48) := k a (ha.trans h48)
  have H := ((((M 36 (by norm_num)).mul (hc 2 h₂)).mul U₄).add
    (((M 48 (by norm_num)).mul (hc 3 h₃)).mul U₂)).add ((M 12 (by norm_num)).mul (hc 4 h₄))
  exact H.mono (by decide) (by decide)

lemma extractR_reg (n : ℕ) (T : TraceBound σ hσ {l}) (ho : Odd L) (d : ℝ)
    (W : Finset Blk) (a : Finset Blk → Fin 6 → ℂ) :
    Reg n (localExtractR (hσ := hσ) (l := l) L d W a) := by
  unfold localExtractR
  refine Reg.sum _ fun Y _ => Reg.sum _ fun x hx => ?_
  have hu (y : E3) (hy : y ∈ cb x) : (L:ℝ)⁻¹ • y ∈ cube l.pos := by
    rw [← (mem_filter.mp hx).2]; exact cb_sub_cube (shrink_cb ho x ⟨y,hy,rfl⟩)
  let b := (((L:ℝ)^(-d):ℝ):ℂ)
  let c := (((L:ℝ)^(-d-1):ℝ):ℂ)
  refine poly_integral n T x _ (max ‖b‖ (max ‖c‖ (∑ i, ‖a Y i‖))) 50 4 ?_
  intro s hs hB
  simp only [max_le_iff] at hB
  have ht (i : {i // i ∈ mi 2}) := trace_poly T hs (l := x)
    ⟨l,mem_singleton_self _⟩ i _ (continuous_const_smul _) hu
  have k (z : ℂ) (hz : ‖z‖ ≤ s.A) := Poly.scalar (μ := volume.restrict (cb x)) (s := s) z hz
  have A (i) := k (a Y i) ((single_le_sum (f := fun j => ‖a Y j‖)
    (fun _ _ => norm_nonneg _) (mem_univ i)).trans hB.2.2)
  have U := (k _ hB.1).mul (ht (zeroIndex 2))
  have P (j : Fin 3) := (k _ hB.2.1).mul (ht (Spatial.first j))
  have H (j : Fin 3) := ((A (j.castAdd 3 + 2)).mul U).mul (P j)
  have R := (((A 0).mul (U.pow 4)).add ((A 1).mul (U.pow 2))).add (((H 0).add (H 1)).add (H 2))
  simp only [extractionPolynomial,Complex.ofReal_mul,Fin.sum_univ_three]
  exact (R.add (A 5)).mono (by decide) (by decide)

lemma F₁_reg (n : ℕ) (hs : 4 ≤ σ) (ho : Odd L) (M : FluctuationLaw D) (u : StepInput σ hσ)
    (W : Finset Blk) (l : Blk) : Reg n (stepF₁ L ε D.cov M.P u W l) :=
  ((extractQ_reg n (trace_bound_uniform hs) D ho.pos _ W).add
    (extractR_reg n (trace_bound_uniform hs) ho _ W _)).sub (Reg.const _)

end Polynomials

/-! 把输入写成一般涨落公式所用的双场活动度。此处只需联合范数有限，
可直接由给定的 P、Q 和 R 三个估计取得。 -/

lemma q_reg (n : ℕ) (hs : 4 ≤ σ) (hL : 0 < L) (i : ℕ) (g : ℂ) (w : WeightedKernels)
    (C : Sm) (hc : ∀ a ∈ mi 2, ∀ x, euclideanLength x ≤ 1 → |(pa a C : E3 → ℝ) x| ≤ K₁)
    (he : ∀ j x, (C : E3 → ℝ) (reflectE j x) = (C : E3 → ℝ) x) :
    Reg n (localQ (hσ := hσ) (X := X) L i g C w) :=
  localQ_activity n σ hs hL g (B := max 1 (max K₁ w.kernelNorm)) (le_max_left ..)
    ((le_max_right ..).trans (le_max_right ..))
    (fun a ha x hx => (hc a ha x hx).trans ((le_max_left ..).trans (le_max_right ..))) he

lemma input_reg (hs : 4 ≤ σ) (ho : Odd L) (D : CovarianceData K₁ σ L ε)
    (hu : InStepRange n L A A κ c ε gbar δ η u) (X : Finset Blk) :
    Reg n (stepInputK L 0 D.cov.C u X) := by
  by_cases hx : IsPoly L 0 X
  · have hq := q_reg (hσ := hσ) (X := X) n hs ho.pos 0 u.g u.w D.C
      (fun a ha y hy => (D.shortDistance a ha y hy).1) D.reflection_C
    exact (hq.mul (potential_reg n (trace_bound_uniform hs) _ _ _).neg.exp).add (hu.regular X hx)
  · rw [show stepInputK L 0 D.cov.C u X = fun _ => 0 from
      funext (stepInputK_supported _ hu.support X hx)]
    exact Reg.const _

lemma jet_add {f r : Field σ hσ X → ℂ} (hf : ContDiff ℝ n f) (hr : ContDiff ℝ n r)
    (h : ℝ) (φ : V) : fieldJet n h (fun x => f x + r x) φ ≤ fieldJet n h f φ + fieldJet n h r φ := by
  unfold fieldJet
  rw [← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [← mul_add,fun_iteratedFDeriv_add_apply (hf.of_le (by exact_mod_cast hj')).contDiffAt
    (hr.of_le (by exact_mod_cast hj')).contDiffAt]
  refine mul_le_mul_of_nonneg_left (iSup_le fun v => ?_) zero_le
  rw [add_apply]
  refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add (sharp_eval_le _ _ (fun i => (v i).property))
    (sharp_eval_le _ _ (fun i => (v i).property))

lemma joint_add {f r : Field σ hσ X → ℂ} {α h : ℝ} (hk : 0 ≤ κ) (ha : 0 ≤ α)
    (hf : ContDiff ℝ n f) (hr : ContDiff ℝ n r) (hf' : fieldNorm n h κ f ≠ ⊤)
    (hr' : fieldNorm n h κ r ≠ ⊤) :
    jointNorm n h κ α (fun ζ x => f (ζ+x) + r (ζ+x)) ≠ ⊤ := by
  have hreg (φ : V) : 1 ≤ largeReg κ φ :=
    Real.one_le_exp (mul_nonneg hk (CubeSobolev.gradient_nn _))
  have hfl (ζ : V) : 1 ≤ fluctReg κ α ζ := one_le_mul_of_one_le_of_one_le (hreg ζ)
    (Real.one_le_exp (mul_nonneg ha (CubeSobolev.mass_nn _)))
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf',hr'⟩)
    (iSup_le fun ζ => iSup_le fun φ => ?_)
  have hg : largeReg κ (ζ + φ) ≤ jointReg κ α ζ φ :=
    (le_mul_of_one_le_right (zero_le_one.trans (hreg _)) (hreg φ)).trans
      (le_mul_of_one_le_right (zero_le_one.trans (one_le_mul_of_one_le_of_one_le
        (hreg _) (hreg φ))) (hfl ζ))
  have hp := zero_lt_one.trans_le ((hreg _).trans hg)
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]
  have hb (k : V → ℂ) : fieldJet n h k (ζ+φ) ≤ fieldNorm n h κ k *
      ENNReal.ofReal (largeReg κ (ζ+φ)) :=
    (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).mp
      (le_iSup (fun v => fieldJet n h k v / ENNReal.ofReal (largeReg κ v)) (ζ+φ))
  have he : fieldJet n h (fun x => f (ζ+x) + r (ζ+x)) φ =
      fieldJet n h (fun x => f x + r x) (ζ+φ) := by
    simp only [fieldJet,iteratedFDeriv_comp_add_left (f := fun x => f x + r x)]
  rw [he]
  refine (jet_add hf hr _ _).trans ((add_le_add (hb f) (hb r)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hg) zero_le

section Meas
local instance (x : Blk) : MeasurableSpace (BlockL2 x) := borel _
local instance (x : Blk) : BorelSpace (BlockL2 x) := ⟨rfl⟩
lemma read_meas {f : Field σ hσ X → ℂ} (hf : Reg n f) (φ : V) :
    Measurable (fun ζ : Sm => f (restrictSmooth σ hσ X ζ + φ)) := by
  let (x : Blk) : SecondCountableTopology (BlockL2 x) := Lp.SecondCountableTopology
  exact hf.smooth.continuous.measurable.comp ((restrictSmooth_measurable σ hσ X).add measurable_const)
end Meas

def Lifted (L : ℕ) (ε : ℝ) (D : Cov) (u : StepInput σ hσ)
    (K : ∀ X, DoubleActivity n σ hσ X) (P : ∀ l : Blk, DoubleActivity n σ hσ {l}) : Prop :=
  (∀ X ζ φ, K X ζ φ = stepInputK L 0 D.C u X (ζ+φ)) ∧
    (∀ l ζ φ, P l ζ φ = localP u.g u.m (D.C 0) (ctAt L ε D) ζ φ)

lemma local_finite (hL : 0 < L) (hp : IsPoly L 0 X) (f : Finset Blk → ℝ≥0∞)
    (hfin : polymerNorm L 0 p f ≠ ⊤) : f X ≠ ⊤ := by
  obtain ⟨x,hx⟩ := hp.1.1
  let S := {Y : Finset Blk // IsPoly L 0 Y ∧ x ∈ Y}
  have hb : polymerWeight L p X * f X ≤ polymerNorm L 0 p f :=
    (ENNReal.le_tsum (f := fun Y : S => polymerWeight L p Y.val * f Y.val)
      (⟨X,hp,hx⟩ : S)).trans
      (le_iSup (fun l : {l : Blk // l.lev = 0} =>
        ∑' Y : {Y : Finset Blk // IsPoly L 0 Y ∧ l.val ∈ Y}, polymerWeight L p Y.val * f Y.val)
        ⟨x,hp.2 _ hx⟩)
  have hw : polymerWeight L p X ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  intro h
  exact (ne_top_of_le_ne_top hfin hb) (by rw [h,ENNReal.mul_top hw])

lemma build (hs : 4 ≤ σ) (ho : Odd L) (ha : 0 < A) (hk : 0 < κ)
    (hk' : 0 < κ') (hd : gbar ∈ Set.Ioc (0:ℝ) 1)
    (H : LocalEstimates n K₁ K₀ Kᵥ Cₗ A κ κ' c (1/8) γK σ L hσ ε gbar p D M)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/6) (hu : InStepRange n L A A κ c ε gbar δ η u) :
    ∃ K : ∀ X, DoubleActivity n σ hσ X, ∃ P : ∀ l : Blk, DoubleActivity n σ hσ {l},
      Lifted L ε D.cov u K P ∧ Fluct.Admissible L (activityRadius c gbar) κ
        (fluctuationStrength L ε κ') K P := by
  have hr (X : Finset Blk) (ζ : Field σ hσ X) := (input_reg hs ho D hu X).shift ζ
  have hp (l : Blk) (ζ : Field σ hσ {l}) : Reg n
      (localP u.g u.m (D.cov.C 0) (ctAt L ε D.cov) ζ) :=
    (((potential_reg n (trace_bound_uniform hs) _ _ _).shift ζ).neg.exp).sub
      (potential_reg n (trace_bound_uniform hs) _ _ _).neg.exp
  let K := fun X ζ => (hr X ζ).choose
  let P := fun l ζ => (hp l ζ).choose
  have he : Lifted L ε D.cov u K P :=
    ⟨fun X ζ => congrFun (hr X ζ).choose_spec,fun l ζ => congrFun (hp l ζ).choose_spec⟩
  refine ⟨K,P,he,fun X hx ζ φ => (he.1 X ζ φ).trans (stepInputK_supported _ hu.support X hx _),
    ?_,?_,?_,?_⟩
  · intro X _ φ
    simp only [he.1]
    exact read_meas (input_reg hs ho D hu X) φ
  · intro l _ φ
    simp only [he.2,localP]
    exact (read_meas (potential_reg n (trace_bound_uniform hs) _ _ _).neg.exp φ).sub measurable_const
  · intro X hx
    simp only [he.1,stepInputK]
    have hb := (H.qBound 0 u.g u.m u.w (coupling_widen ha hd hδ' hu.couplings) hu.kernels).1
    have hQ := q_reg (hσ := hσ) (X := X) n hs ho.pos 0 u.g u.w D.C
      (fun a ha y hy => (D.shortDistance a ha y hy).1) D.reflection_C
    have hF := hQ.mul (potential_reg n (trace_bound_uniform hs) u.g u.m (D.cov.C 0)).neg.exp
    have hR : Reg n (u.R X) := hu.regular X hx
    apply joint_add hk.le (by unfold fluctuationStrength; positivity) hF.smooth hR.smooth
    · exact local_finite ho.pos hx (p := p) (fun Y => fieldNorm n (activityRadius c gbar) κ
        (QEstimate.weighted (hσ := hσ) (X := Y) L 0 u.g u.m D.C u.w))
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)
    · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((le_polymerNorm ho.pos le_rfl hx
          (fun Y => fieldNorm n (activityRadius c gbar) κ (u.R Y))).trans hu.activity)
  · intro l _
    simp only [he.2,ctAt,show -(2*scalingDimension ε) = -(3-ε)/2 by unfold scalingDimension; ring]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (H.pBound l _ _ _ hδ hδ' hu.couplings).1

section AverageFamily
open Joint Reblock
variable {K : ∀ X, DoubleActivity n σ hσ X} {P : ∀ l : Blk, DoubleActivity n σ hσ {l}}
    {S : Finset Label} {α h : ℝ} {μ : Measure Sm}

lemma sample_reg (K : ∀ X, DoubleActivity n σ hσ X) (P : ∀ l : Blk, DoubleActivity n σ hσ {l})
    (S : Finset Label) (ζ : Sm) : Reg n (Fluct.sample K P S ζ) := by
  let z := restrictSmooth σ hσ (occ S) ζ
  change Reg n (fun φ => ∏ i ∈ S, piece (Fluct.data K P) i z φ)
  refine Reg.prod S fun i hi => ?_
  have hr (ψ : Field σ hσ (site i)) : Reg n (Fluct.data K P i ψ) := by
    cases i with
    | inl X => exact ⟨K X ψ,rfl⟩
    | inr l => exact ⟨P l ψ,rfl⟩
  unfold piece
  simp only [dif_pos (subset_site hi)]
  exact (hr _).restrict _

lemma sample_average (ho : Odd L) (hc : Ok (Tch L) S) (hs : 4 ≤ σ) (hh : 0 < h)
    (hk : 0 < κ) (H : Fluct.Admissible L h κ α K P)
    (hy : ∀ x ∈ occ S, x.lev = 0)
    (hi : Integrable (fun ζ => fluctReg (3*κ) α (restrictSmooth σ hσ (occ S) ζ)) μ) :
    Reg n (fun φ => ∫ ζ, Fluct.sample K P S ζ φ ∂μ) := by
  let R := restrictSmooth σ hσ (occ S)
  let N := fun i => Fluct.size false n h κ α (Fluct.data K P i)
  let a := ∏ i ∈ S, N i
  have ha : a ≠ ⊤ := ENNReal.prod_ne_top fun i hi => H.finite hy i hi
  refine average (trace_bound_uniform hs) hh (sample_reg _ _ _)
    (fun φ => (H.measurable hy φ).aestronglyMeasurable) ?_
  intro x
  obtain ⟨D,hD,hu⟩ := largeReg_locally_bounded (by positivity : 0 ≤ 3*κ) x
  refine ⟨_,hu,_,(hi.mul_const D).const_mul a.toReal,
    fun _ => by unfold fluctReg largeReg; positivity,fun ζ φ hφ => ?_⟩
  have he : jointReg κ α (R ζ) φ ≤ fluctReg (3*κ) α (R ζ) * largeReg (3*κ) φ := by
    simp only [jointReg,fluctReg,largeReg,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (GaussianSquare.grad_add (R ζ) φ) hk.le]
  refine (Fluct.sample_jet ho hc false hh ζ φ (N := N) (K := K) (P := P)
    (fun _ _ => le_rfl)).trans ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal ha]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (he.trans
    (mul_le_mul_of_nonneg_left hφ (by unfold fluctReg largeReg; positivity)))) zero_le

lemma fluct_reg (ho : Odd L) (hs : 4 ≤ σ) (hh : 0 < h) (hk : 0 < κ)
    (hd : 0 ≤ scalingDimension ε) (H : Fluct.Admissible L h κ α K P)
    (hi : ∀ Y, (∀ x ∈ Y, x.lev = 0) →
      Integrable (fun ζ => fluctReg (3*κ) α (restrictSmooth σ hσ Y ζ)) μ)
    (D : Cov) (g m : ℂ) (hz : IsPoly L 1 Z) :
    Reg n (fluctuationFor n L ho ε D μ g m K P Z) := by
  rw [Fluct.step_eq hz]
  refine Reg.sum _ fun S hS => ?_
  by_cases hc : Ok (Tch L) S
  swap
  · unfold Fluct.term
    simp only [wgt,if_neg hc]
    exact Reg.const _
  have he : Extraction.supp (cl (up (L := L))) S = Z := (mem_filter.mp hS).2
  have hy : ∀ x ∈ occ S, x.lev = 0 :=
    fun x hx => kids_level ho (i := 0) hz.2 x (fine_subset ho hz he hx)
  rw [Fluct.term_eq hz he hc]
  refine ((sample_average ho hc hs hh hk H hy (hi _ hy)).shrink ho hd _).mul ?_
  rw [← funext (uncovered_eq (hσ := hσ) ho ε D g m hz.2 (fine_subset ho hz he))]
  refine Reg.prod _ fun l hl => ?_
  have hl' := (mem_sdiff.mp hl).1
  simp only [singleWeight,dif_pos hl']
  exact (((potential_reg n (trace_bound_uniform hs) _ _ _).restrict
    (singleton_subset_iff.mpr hl')).neg.exp).shrink ho hd _
end AverageFamily

/-! 具体 `concreteK` 及抽取的局部性。抽取和中的中间集可能不连通，
此时涨落和为零。 -/

def fineK (ho : Odd L) (ε : ℝ) (D : Cov) (u : StepInput σ hσ) (φ : Field σ hσ Z)
    (X : Finset Blk) (ζ : Sm) :=
  if hX : ∀ x ∈ X, up (L := L) x ∈ Z then
    stepInputK L 0 D.C u X (restrictSmooth σ hσ X ζ + shrinkField ho (scalingDimension ε) hX φ)
  else 0

def mark (L : ℕ) (ε : ℝ) (D : Cov) (P : Measure Sm) (u : StepInput σ hσ)
    (φ : Field σ hσ Z) (W : Finset Blk) (l : Blk) :=
  if hl : l ∈ Z then stepF₀ L ε D P u W l +
    stepF₁ L ε D P u W l (restrictField (singleton_subset_iff.mpr hl) φ) else 0

def vac (L : ℕ) (ε : ℝ) (D : Cov) (P : Measure Sm) (u : StepInput σ hσ) (l : Blk) :=
  ∑ W ∈ sm L l, stepF₀ L ε D P u W l

lemma scale_two (ε : ℝ) : -(2*scalingDimension ε) = -(3-ε)/2 := by unfold scalingDimension; ring
lemma scale_four (ε : ℝ) : 3-4*scalingDimension ε = ε := by unfold scalingDimension; ring

lemma display (ho : Odd L) (ε : ℝ) (D : Cov) (P : Measure Sm) (u : StepInput σ hσ)
    (hz : IsPoly L 1 Z) (φ : Field σ hσ Z) :
    concreteK L ho (scalingDimension ε) D P id u Z φ =
      finiteStep L P (nb Z) (fineWeight ho ε D u.g u.m φ)
        (fineK ho ε D u φ) (fineDifference ho ε D u.g u.m φ)
        (mark L ε D P u φ) (vac L ε D P u) Z := by
  unfold mark vac fineWeight fineK fineDifference
  simp only [concreteK,if_pos hz,scale_four,scale_two,stepF₀,stepF₁,ctAt,id_eq]
  rfl

lemma inside (ho : Odd L) (ε : ℝ) (D : Cov) (P : Measure Sm) (u : StepInput σ hσ)
    (hz : IsPoly L 1 Z) (φ : Field σ hσ Z)
    {K : ∀ X, DoubleActivity n σ hσ X} {J : ∀ l : Blk, DoubleActivity n σ hσ {l}}
    (H : Lifted L ε D u K J) (hs : SupportedOnPolymers L 0 u.R) (hx : X ⊆ Z) :
    fluctStep L P (kids L (nb Z)) (fineWeight ho ε D u.g u.m φ)
        (fineK ho ε D u φ) (fineDifference ho ε D u.g u.m φ) X =
      fluctuationFor n L ho ε D P u.g u.m K J X (restrictField hx φ) := by
  by_cases hX : IsPoly L 1 X
  · simp only [fluctuationFor,if_pos hX]
    refine fluctuation_local ho (nb_lev hz.2) (hx.trans (self_nb _)) P ?_ ?_ ?_
    · intro x hu
      rw [fineWeight,dif_pos (hx hu),dif_pos hu]
      rfl
    · intro Y hy
      funext ζ
      rw [fineK,dif_pos (fun _ h => hx (hy _ h)),dif_pos hy,H.1]
      rfl
    · intro x hu
      funext ζ
      rw [fineDifference,dif_pos (hx hu),dif_pos hu,H.2]
      rfl
  · simp only [fluctuationFor,if_neg hX]
    refine fluctuation_disconnected ho _ _ _ _ _ ?_ (fun h => hX ⟨h,fun _ hm => hz.2 _ (hx hm)⟩)
    intro Y hn
    funext ζ
    unfold fineK
    split
    · exact stepInputK_supported _ hs _ (fun h => hn h.1) _
    · rfl

open Extraction in
lemma extract_reg (n L : ℕ) (Λ : Finset Blk) (v : Blk → V → ℂ) (k : Finset Blk → V → ℂ)
    (f : Finset Blk → Blk → V → ℂ) (e : Blk → ℂ)
    (hv : ∀ l, Reg n (v l)) (hk : ∀ Y, Reg n (k Y)) (hf : ∀ W l, Reg n (f W l)) :
    Reg n (fun φ : V => extractStep L Λ (fun l => v l φ) (fun Y => k Y φ)
      (fun W l => f W l φ) e X) := by
  simp only [extractStep,extr,Extraction.act]
  refine (Reg.const _).mul (Reg.sum _ fun C _ => ?_)
  unfold term
  by_cases ho : Valid (Tch L) C
  · simp only [if_pos ho,Kt,Jp,Extraction.act]
    refine ((Reg.prod _ fun l _ => (hv l).mul
      (Reg.prod _ fun W _ => (hf W l).exp)).mul (Reg.prod _ fun Y _ => ?_)).mul
        (Reg.prod _ fun W _ => (Reg.prod _ fun l _ => (hf W l).neg.exp).sub (Reg.const _))
    exact (hk Y).sub ((Reg.prod _ fun l _ => hv l).mul
      (Reg.sum _ fun S _ => Reg.prod _ fun W _ =>
        (Reg.prod _ fun l _ => (hf W l).exp).sub (Reg.const _)))
  · simp only [if_neg ho]; exact Reg.const _

lemma concrete_reg (hs : 4 ≤ σ) (ho : Odd L) (h₁ : 0 < K₁) (ha : 0 < A) (hk : 0 < κ)
    (hk' : κ' ∈ Set.Ioc 0 κ) (hb : 10*κ ≤ GaussianSquare.budget K₁ σ)
    (hc : 0 < c) (he : ε ∈ Set.Ioc (0:ℝ) (1/5)) (hd : gbar ∈ Set.Ioc (0:ℝ) 1)
    (H : LocalEstimates n K₁ K₀ Kᵥ Cₗ A κ κ' c (1/8) γK σ L hσ ε gbar p D M)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/6) (hu : InStepRange n L A A κ c ε gbar δ η u)
    (hz : IsPoly L 1 Z) : Reg n (concreteK L ho (scalingDimension ε) D.cov M.P id u Z) := by
  obtain ⟨K,P,hK,had⟩ := build hs ho ha hk hk'.1 hd H hδ hδ' hu
  have hh : 0 < activityRadius c gbar := mul_pos hc (Real.rpow_pos_of_pos hd.1 _)
  have hs' : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [he.2]
  have hi (Y : Finset Blk) (hy : ∀ x ∈ Y, x.lev = 0) :
      Integrable (fun ζ => fluctReg (3*κ) (fluctuationStrength L ε κ')
        (restrictSmooth σ hσ Y ζ)) M.P :=
    (regulator_bound (hσ := hσ) h₁ (by positivity : 0 < 3*κ) (by linarith)
      ⟨hk'.1,by linarith [hk'.2]⟩ ho.pos he.1 M hy 0).2.1
  let v (l : Blk) (φ : Field σ hσ Z) := if hl : l ∈ Z then
    Complex.exp (-coarsePotential L ε D.cov u.g u.m (restrictField (singleton_subset_iff.mpr hl) φ))
    else 1
  let k (Y : Finset Blk) (φ : Field σ hσ Z) := if hy : Y ⊆ Z then
    fluctuationFor n L ho ε D.cov M.P u.g u.m K P Y (restrictField hy φ) else 0
  let f W l (φ : Field σ hσ Z) := mark L ε D.cov M.P u φ W l
  have heq : concreteK L ho (scalingDimension ε) D.cov M.P id u Z =
      fun φ => extractStep L (nb Z) (fun l => v l φ) (fun Y => k Y φ) (fun W l => f W l φ)
        (vac L ε D.cov M.P u) Z := by
    funext φ
    rw [display ho ε D.cov M.P u hz,finiteStep,image_kids ho (i := 0) (nb_lev hz.2),
      blocked_fineWeight ho ε D.cov u.g u.m hz.2 φ]
    refine extractStep_local _ _ _ _ _ fun Y hy => ?_
    rw [show k Y φ = _ from dif_pos hy]
    exact inside ho ε D.cov M.P u hz φ hK hu.support hy
  rw [heq]
  refine extract_reg n L _ v k f _ ?_ ?_ ?_
  · intro l
    unfold v
    by_cases hl : l ∈ Z
    · simp only [dif_pos hl,coarsePotential]
      exact ((potential_reg n (trace_bound_uniform hs) _ _ _).restrict _).neg.exp
    · simp only [dif_neg hl]; exact Reg.const _
  · intro Y
    unfold k
    by_cases hy : Y ⊆ Z
    swap
    · simp only [dif_neg hy]; exact Reg.const _
    simp only [dif_pos hy]
    by_cases hp : IsPoly L 1 Y
    · exact (fluct_reg ho hs hh hk hs' had hi D.cov u.g u.m hp).restrict _
    · simp only [fluctuationFor,if_neg hp]; exact Reg.const _
  · intro W l
    unfold f mark
    by_cases hl : l ∈ Z
    · simp only [dif_pos hl]
      exact (Reg.const _).add ((F₁_reg n hs ho M u W l).restrict _)
    · simp only [dif_neg hl]; exact Reg.const _

lemma step_reg (hs : 4 ≤ σ) (ho : Odd L) (h₁ : 0 < K₁) (ha : 0 < A) (hk : 0 < κ)
    (hk' : κ' ∈ Set.Ioc 0 κ) (hb : 10*κ ≤ GaussianSquare.budget K₁ σ)
    (hc : 0 < c) (he : ε ∈ Set.Ioc (0:ℝ) (1/5)) (hd : gbar ∈ Set.Ioc (0:ℝ) 1)
    (H : LocalEstimates n K₁ K₀ Kᵥ Cₗ A κ κ' c (1/8) γK σ L hσ ε gbar p D M)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/6) (hu : InStepRange n L A A κ c ε gbar δ η u)
    (v : WeightedKernels) (hz : IsPoly L 1 Z) :
    Reg n ((concreteStep L ho (scalingDimension ε) D.cov M.P id v u).R Z) := by
  let y := concreteStep L ho (scalingDimension ε) D.cov M.P id v u
  have hq := q_reg (hσ := hσ) (X := Z) n hs ho.pos 1 y.g y.w D.Cp
    (fun a ha z hz => (D.shortDistance a ha z hz).2) D.reflection_Cp
  exact (concrete_reg hs ho h₁ ha hk hk' hb hc he hd H hδ hδ' hu hz).sub
    (hq.mul (potential_reg n (trace_bound_uniform hs) y.g y.m (D.cov.Cp 0)).neg.exp)

/-! 实性和场的偶性。在噪声上用测度保持的等价变换，故换元恒等式
对任意给定的有限和成立。 -/

lemma fluct_neg (ho : Odd L) (M : FluctuationLaw D) (hu : SupportedOnPolymers L 0 u.R)
    (hs : RemainderSymmetry L 0 u.R) (φ : Field σ hσ Z) (X : Finset Blk) :
    fluctStep L M.P (kids L (nb Z)) (fineWeight ho ε D.cov u.g u.m (-φ))
        (fineK ho ε D.cov u (-φ)) (fineDifference ho ε D.cov u.g u.m (-φ)) X =
      fluctStep L M.P (kids L (nb Z)) (fineWeight ho ε D.cov u.g u.m φ)
        (fineK ho ε D.cov u φ) (fineDifference ho ε D.cov u.g u.m φ) X := by
  have hv : fineWeight ho ε D.cov u.g u.m (-φ) = fineWeight ho ε D.cov u.g u.m φ := by
    funext x
    simp only [fineWeight,map_neg,potential_neg MeasurableSet.univ]
  have hK (Y : Finset Blk) (ζ : Sm) : fineK ho ε D.cov u (-φ) Y (-ζ) = fineK ho ε D.cov u φ Y ζ := by
    simp only [fineK,map_neg,← neg_add,stepInputK_neg hu hs]
  have hP (l : Blk) (ζ : Sm) :
      fineDifference ho ε D.cov u.g u.m (-φ) l (-ζ) = fineDifference ho ε D.cov u.g u.m φ l ζ := by
    simp only [fineDifference,localP,map_neg,← neg_add,potential_neg MeasurableSet.univ]
  rw [hv]
  unfold fluctStep Reblock.𝒮 Extraction.act
  refine sum_congr rfl fun S _ => ?_
  unfold Reblock.wgt
  split_ifs
  · dsimp only
    rw [M.integral_flip]
    simp only [Pi.mul_apply,prod_apply,hK,hP]
  · rfl

lemma even (ho : Odd L) (M : FluctuationLaw D) (hu : SupportedOnPolymers L 0 u.R)
    (hs : RemainderSymmetry L 0 u.R) (v : WeightedKernels) (hz : IsPoly L 1 Z)
    (φ : Field σ hσ Z) :
    (concreteStep L ho (scalingDimension ε) D.cov M.P id v u).R Z (-φ) =
      (concreteStep L ho (scalingDimension ε) D.cov M.P id v u).R Z φ := by
  have hv : fineWeight ho ε D.cov u.g u.m (-φ) = fineWeight ho ε D.cov u.g u.m φ := by
    funext x
    simp only [fineWeight,map_neg,potential_neg MeasurableSet.univ]
  have hm : mark L ε D.cov M.P u (-φ) = mark L ε D.cov M.P u φ := by
    funext W l
    simp only [mark,stepF₁,map_neg,extractF₁_neg ho]
  have hF := funext (fluct_neg ho M hu hs φ)
  rw [hv] at hF
  simp only [concreteStep,localQ_neg,potential_neg MeasurableSet.univ,display ho _ _ _ u hz,
    finiteStep,hv,hm,hF]

lemma real_K (ho : Odd L) (M : FluctuationLaw D) (hu : SupportedOnPolymers L 0 u.R)
    (hr : RealInput L 0 u) (hz : IsPoly L 1 Z) (φ : Field σ hσ Z) :
    conj (concreteK L ho (scalingDimension ε) D.cov M.P id u Z φ) =
      concreteK L ho (scalingDimension ε) D.cov M.P id u Z φ := by
  have hg := Complex.conj_eq_iff_im.mpr hr.1
  have hm := Complex.conj_eq_iff_im.mpr hr.2.1
  have hf := Reality.frozen hr hu ε D.cov M.P
  rw [display ho ε D.cov M.P u hz]
  apply Reality.real_finite
  · intro x
    unfold fineWeight
    split <;> simp only [← Complex.exp_conj,map_neg,Reality.potential_real hg hm,map_one]
  · intro Y ζ
    unfold fineK
    split
    · exact Reality.stepInput_real hr hu _ _ _
    · exact map_zero _
  · intro x ζ
    unfold fineDifference
    split <;> simp only [localP,map_sub,← Complex.exp_conj,map_neg,Reality.potential_real hg hm,map_zero]
  · intro W l
    unfold mark
    split
    · rw [map_add,(hf W l).1,(hf W l).2]
    · exact map_zero _
  · intro l
    rw [vac,map_sum]
    exact sum_congr rfl fun W _ => (hf W l).1

lemma real_couplings (M : FluctuationLaw D) (hu : SupportedOnPolymers L 0 u.R)
    (hr : RealInput L 0 u) :
    let gm := nextCouplings L (scalingDimension ε) D.cov u.g u.m (stepRCoef L ε D.cov M.P u)
    conj gm.1 = gm.1 ∧ conj gm.2 = gm.2 := by
  have hg := Complex.conj_eq_iff_im.mpr hr.1
  have hm := Complex.conj_eq_iff_im.mpr hr.2.1
  simp only [nextCouplings,map_mul,map_sub,map_pow,map_ofNat,map_sum,Complex.conj_ofReal,
    hg,hm,Reality.coeff hr hu,and_self]

lemma real_kernels (hr : RealInput L 0 u) {v : WeightedKernels} (hv : CovarianceKernels L ε D.cov v)
    (hl : 1 ≤ (L:ℝ)) :
    ∀ p, ∀ᵐ x : R3, ((v + u.w.dilate L (scalingDimension ε) hl).rep p x).im = 0 := by
  have h₁ : ofWeighted v ∈ realKernelSpace := by
    apply (WeightedKernels.real_rep_iff v).mp
    intro j
    filter_upwards [hv j] with x hx
    rw [hx,Complex.ofReal_im]
  have h₂ : ofWeighted u.w ∈ realKernelSpace := (WeightedKernels.real_rep_iff u.w).mp hr.2.2.1
  have h₃ := kernelDilation_real hl (scalingDimension ε) h₂
  change ofWeighted ((toWeighted (ofWeighted u.w)).dilate L _ _) ∈ realKernelSpace at h₃
  rw [toWeighted_ofWeighted] at h₃
  exact (WeightedKernels.real_rep_iff _).mpr (realKernelSpace.add_mem h₁ h₃)

lemma real_Q {w : WeightedKernels} (hg : conj g = g)
    (hw : ∀ p, ∀ᵐ x : R3, (w.rep p x).im = 0) (C : E3 → ℝ) (φ : V) (hp : IsPoly L 1 X) :
    conj (localQ L 1 g C w φ) = localQ L 1 g C w φ := by
  have hd : Measure.QuasiMeasurePreserving (fun z : E3 × E3 => z.1 - z.2)
      (volume : Measure (E3 × E3)) volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.comp
      (measurePreserving_sub_prod (volume : Measure E3) volume).quasiMeasurePreserving
  have he := (PiLp.volume_preserving_toLp (ι := Fin 3)).quasiMeasurePreserving.comp hd
  have ha (j) : ∀ᵐ z : E3 × E3 ∂volume.restrict (tX X),
      conj (w.rep j (WithLp.toLp 2 (z.1-z.2))) = w.rep j (WithLp.toLp 2 (z.1-z.2)) :=
    ae_restrict_of_ae (he.ae (show ∀ᵐ x : R3, conj (w.rep j x) = w.rep j x from
      (hw j).mono fun _ h => Complex.conj_eq_iff_im.mpr h))
  rw [localQ,if_pos hp,map_mul,map_pow,hg,← integral_conj]
  refine congrArg (_ * ·) (integral_congr_ae ?_)
  filter_upwards [ha 0,ha 1,ha 2] with z h₀ h₁ h₂
  simp only [map_sub,map_mul,map_ofNat,Complex.conj_ofReal,h₀,h₁,h₂]

lemma real_step (ho : Odd L) (M : FluctuationLaw D) (hu : SupportedOnPolymers L 0 u.R)
    {v : WeightedKernels} (hv : CovarianceKernels L ε D.cov v) (hr : RealInput L 0 u) :
    RealInput L 1 (concreteStep L ho (scalingDimension ε) D.cov M.P id v u) := by
  let y := concreteStep L ho (scalingDimension ε) D.cov M.P id v u
  have hgm : conj y.g = y.g ∧ conj y.m = y.m := by
    simp only [y,concreteStep,scale_two]
    exact real_couplings M hu hr
  have hw : ∀ p, ∀ᵐ x : R3, (y.w.rep p x).im = 0 :=
    real_kernels hr hv (by exact_mod_cast ho.pos)
  refine ⟨Complex.conj_eq_iff_im.mp hgm.1,Complex.conj_eq_iff_im.mp hgm.2,hw,fun X hx φ => ?_⟩
  apply Complex.conj_eq_iff_im.mp
  change conj (concreteK L ho (scalingDimension ε) D.cov M.P id u X φ -
    localQ L 1 y.g D.cov.Cp y.w φ * Complex.exp (-potential Set.univ y.g y.m (D.cov.Cp 0) φ)) = _
  rw [map_sub,real_K ho M hu hr hx,map_mul,real_Q hgm.1 hw _ _ hx,← Complex.exp_conj,
    map_neg,Reality.potential_real hgm.1 hgm.2]
  rfl

/-! 坐标反射。直接比较沿三个光滑方向的平均，只有混合系数的变号
需要使用平均函数二阶导数的双线性。 -/
section Reflection
open Mirror MeasureTheory.Measure
open private BMS.mixedJet_neg BMS.bar_reflect from ConformalPhi4.BMSExtractionSymmetry
variable {i : Fin 3}

lemma avg_smooth (hn : 9 ≤ n) (hl : 1 ≤ L)
    (H : LocalEstimates n K₁ K₀ Kᵥ Cₗ A κ κ' c (1/8) γK σ L hσ ε gbar p D M)
    (hu : InStepRange n L A A κ c ε gbar δ η u) (hx : IsPoly L 0 X) :
    ContDiff ℝ 9 (averagedR M.P (restrictSmooth σ hσ X) (u.R X)) := by
  obtain ⟨K,hK⟩ := hu.regular X hx
  have hf := le_polymerNorm hl le_rfl hx (fun X => fieldNorm n (activityRadius c gbar) κ (u.R X))
  have ht := le_polymerNorm hl le_rfl hx (fun X => zeroFieldNorm n (referenceRadius L ε) (u.R X))
  rw [← hK] at hf ht ⊢
  have hc := (H.taylorFluctuation 0 X hx K (ENNReal.add_ne_top.mpr
    ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht.trans hu.zeroActivity),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hf.trans hu.activity))⟩)).2.1
  exact hc.of_le (by exact_mod_cast hn)

lemma mixed_neg (M : FluctuationLaw D) (u : StepInput σ hσ)
    (hs : RemainderSymmetry L 0 u.R) (i : Fin 3) (hx : IsPoly L 0 X)
    (hc : ContDiff ℝ 9 (averagedR M.P (restrictSmooth σ hσ X) (u.R X))) :
    stepRCoef L ε D.cov M.P u (mirror i X) (i.castAdd 3 + 2) =
      -stepRCoef L ε D.cov M.P u X (i.castAdd 3 + 2) := by
  let Y := mirror i X
  let J (Z : Finset Blk) (f : Sm) := iteratedDeriv 2 (fun t : ℝ =>
    averagedR M.P (restrictSmooth σ hσ Z) (u.R Z) (t • restrictSmooth σ hσ Z f)) 0
  let f := crdF i (bar X i)
  let f' := crdF i (bar Y i)
  have hJ (a b : Sm) (h : reflectSmooth i a = b) : J Y b = J X a :=
    Mirror.direction M u hs hx h 2
  have hconst : reflectSmooth i (cst 1) = cst 1 := by ext z; rfl
  have hreflect : reflectSmooth i (-f) = f' := by
    ext z
    change -((reflectE i z) i - bar X i) = z i - bar Y i
    simp [reflectE_apply,Y,mirror,BMS.bar_reflect,add_comm]
  have hadd : reflectSmooth i (cst 1 + -f) = cst 1 + f' := by
    rw [← hconst,← hreflect]
    ext z; rfl
  have hmix : J Y (cst 1 + f') - J Y (cst 1) - J Y f' =
      -(J X (cst 1 + f) - J X (cst 1) - J X f) := by
    rw [hJ _ _ hadd,hJ _ _ hconst,hJ _ _ hreflect]
    simpa only [J,← map_add,← map_neg] using BMS.mixedJet_neg hc
      (restrictSmooth σ hσ X (cst 1)) (restrictSmooth σ hσ X f)
  have hcard : (mirror i X).card = X.card := card_image_of_injective X (Mirror.inj i)
  simp only [stepRCoef,extractR,Mirror.mixed,hcard,← map_add]
  change _ * ((J Y (cst 1 + f') - J Y (cst 1) - J Y f') / 2) =
    -(_ * ((J X (cst 1 + f) - J X (cst 1) - J X f) / 2))
  rw [hmix]
  ring

lemma jet_rule (hn : 9 ≤ n) (hl : 1 ≤ L)
    (H : LocalEstimates n K₁ K₀ Kᵥ Cₗ A κ κ' c (1/8) γK σ L hσ ε gbar p D M)
    (hu : InStepRange n L A A κ c ε gbar δ η u) (i : Fin 3) (hx : IsPoly L 0 X) :
    JetRule i (stepRCoef L ε D.cov M.P u X) (stepRCoef L ε D.cov M.P u (mirror i X)) := by
  have hconst : reflectSmooth i (cst 1) = cst 1 := by ext z; rfl
  have hc := Mirror.direction M u hu.symmetry hx hconst
  have hcard : (mirror i X).card = X.card := card_image_of_injective X (Mirror.inj i)
  refine ⟨?_,?_,?_,?_⟩
  · simp only [stepRCoef,extractR,hcard,hc]; exact (scalar_eq _ _ _ _ _ _ _ _ _).1
  · simp only [stepRCoef,extractR,hcard,hc]; exact (scalar_eq _ _ _ _ _ _ _ _ _).2.1
  · simp only [stepRCoef,extractR,hcard,hc]; exact (scalar_eq _ _ _ _ _ _ _ _ _).2.2
  intro j
  split_ifs with he
  · subst j
    exact mixed_neg M u hu.symmetry i hx (avg_smooth hn hl H hu hx)
  have hb : bar (mirror i X) j = bar X j := by
    rw [bar,bar,hcard,sum_image (f := fun x => (x.pos j : ℝ)) (Mirror.inj i).injOn]
    simp [reflectBlock,he]
  have hf : reflectSmooth i (crdF j (bar X j)) = crdF j (bar (mirror i X) j) := by
    ext z
    change reflectE i z j - bar X j = z j - bar (mirror i X) j
    simp [reflectE_apply,hb,he]
  have hh : reflectSmooth i (cst 1 + crdF j (bar X j)) =
      cst 1 + crdF j (bar (mirror i X) j) := by
    rw [← hf,← hconst]; ext z; rfl
  have h₁ := Mirror.direction M u hu.symmetry hx hf 2
  have h₂ := Mirror.direction M u hu.symmetry hx hh 2
  simp only [map_add] at h₂
  simp only [stepRCoef,extractR,Mirror.mixed,hcard,hc,h₁,h₂]

lemma fine_reflect (ho : Odd L) (D : CovarianceData K₁ σ L ε) (hu : SupportedOnPolymers L 0 u.R)
    (hs : RemainderSymmetry L 0 u.R) {φ : Field σ hσ Z} {ψ : Field σ hσ (mirror i Z)}
    (h : Rel i φ ψ) (X : Finset Blk) (ζ : Sm) :
    fineK ho ε D.cov u ψ (mirror i X) (reflectSmooth i ζ) = fineK ho ε D.cov u φ X ζ := by
  unfold fineK
  have he : (∀ x ∈ mirror i X, up (L := L) x ∈ mirror i Z) ↔ (∀ x ∈ X, up (L := L) x ∈ Z) := by
    simp only [mirror,forall_mem_image,mem_parent ho i]
  by_cases hx : ∀ x ∈ X, up (L := L) x ∈ Z
  · rw [dif_pos (he.mpr hx),dif_pos hx]
    exact Mirror.input i u hu hs D _ _ _ ((Rel.smooth i _ _ ζ).add (h.shrink ho _ hx (he.mpr hx)))
  · rw [dif_neg (mt he.mp hx),dif_neg hx]

lemma reflect_K (ho : Odd L) (M : FluctuationLaw D)
    (hs : SupportedOnPolymers L 0 u.R) (hu : RemainderSymmetry L 0 u.R)
    (hm : ∀ X, IsPoly L 0 X → JetRule i (stepRCoef L ε D.cov M.P u X)
      (stepRCoef L ε D.cov M.P u (mirror i X))) (hz : IsPoly L 1 Z)
    {φ : Field σ hσ Z} {ψ : Field σ hσ (mirror i Z)} (h : Rel i φ ψ) :
    concreteK L ho (scalingDimension ε) D.cov M.P id u (mirror i Z) ψ =
      concreteK L ho (scalingDimension ε) D.cov M.P id u Z φ := by
  have hf (W l) : stepF₀ L ε D.cov M.P u (mirror i W) (reflectBlock i l) =
      stepF₀ L ε D.cov M.P u W l := F₀_eq ho i hm D _ _ W l
  rw [display ho _ _ _ u ((Mirror.poly i).mpr hz),display ho _ _ _ u hz,nb_map]
  refine mirror_finite ho i _ (h.fine_weight ho _ _ _ _)
    (fine_reflect ho D hs hu h) (h.fine_difference ho _ _ _ _) ?_ ?_ _
  · intro W l
    unfold mark
    by_cases hl : l ∈ Z
    · have hl' := (Mirror.mem i l Z).mpr hl
      rw [dif_pos hl,dif_pos hl',hf]
      exact congrArg (_ + ·) (F₁_eq ho i hm D
        (h.restrict (singleton_subset_iff.mpr hl) (singleton_subset_iff.mpr hl')) _ _ W)
    · rw [dif_neg hl,dif_neg (mt (Mirror.mem i l Z).mp hl)]
  · intro l
    rw [vac,vac,← sm_reflect ho.pos,sum_image (injX i).injOn]
    exact sum_congr rfl fun W _ => hf W l

lemma reflect_Q {φ : V} {ψ : Field σ hσ (mirror i X)} (h : Rel i φ ψ)
    (D : CovarianceData K₁ σ L ε) (g : ℂ) (w : WeightedKernels) (hx : IsPoly L 1 X) :
    localQ L 1 g D.cov.Cp w ψ = localQ L 1 g D.cov.Cp w φ := by
  simp only [localQ,if_pos hx,if_pos ((Mirror.poly i).mpr hx)]
  congr 1
  rw [← (pair_mp i X).map_eq,integral_map_equiv]
  apply integral_congr_ae
  have hf : ∀ᵐ z ∂(volume : Measure (E3 × E3)), fieldValue ψ z.1 =
      fieldValue φ (reflectE i z.1) := by
    rw [volume_eq_prod]; exact quasiMeasurePreserving_fst.ae_eq h.value
  have hs : ∀ᵐ z ∂(volume : Measure (E3 × E3)), fieldValue ψ z.2 =
      fieldValue φ (reflectE i z.2) := by
    rw [volume_eq_prod]; exact quasiMeasurePreserving_snd.ae_eq h.value
  filter_upwards [ae_restrict_of_ae hf,ae_restrict_of_ae hs,
    ae_restrict_of_ae (reflected_kernel w i 0),ae_restrict_of_ae (reflected_kernel w i 1),
    ae_restrict_of_ae (reflected_kernel w i 2)] with z h₁ h₂ h₃ h₄ h₅
  have he : (D.Cp : E3 → ℝ) (reflectE i z.1-reflectE i z.2) = (D.Cp : E3 → ℝ) (z.1-z.2) := by
    rw [← Mirror.sub]; exact D.reflection_Cp _ _
  simp only [show pair i z = (reflectE i z.1,reflectE i z.2) from rfl,h₁,h₂,h₃,h₄,h₅,he]

lemma reflected (ho : Odd L) (M : FluctuationLaw D)
    (hs : SupportedOnPolymers L 0 u.R) (hu : RemainderSymmetry L 0 u.R)
    (v : WeightedKernels) (hz : IsPoly L 1 Z) (i : Fin 3)
    (hm : ∀ X, IsPoly L 0 X → JetRule i (stepRCoef L ε D.cov M.P u X)
      (stepRCoef L ε D.cov M.P u (mirror i X)))
    (φ : Field σ hσ Z) (ψ : Field σ hσ (mirror i Z))
    (h : RelatedFields (reflectBlock i) (reflectE i) (fun a => (-1 : ℝ) ^ a i) φ ψ) :
    (concreteStep L ho (scalingDimension ε) D.cov M.P id v u).R (mirror i Z) ψ =
      (concreteStep L ho (scalingDimension ε) D.cov M.P id v u).R Z φ := by
  have hr : Rel i φ ψ := by
    rintro x ⟨y,hy⟩ rfl a
    exact h x hy a
  simp only [concreteStep,reflect_K ho M hs hu hm hz hr,reflect_Q hr D _ _ hz,hr.potential_eq]

end Reflection

/-! 平移。粗层移动 `t` 时细层须移动 `L t`；接触关系只在各自同层
集合内保持。先限制到相应层，再分别重标记两个连通和。 -/
namespace Move
open Volume Cluster Polymer Reblock Extraction
variable {t : Grid} {i : ℕ}

abbrev tr (t : Grid) := image (translateBlock t)

lemma inj (t : Grid) : Function.Injective (tr t) := image_injective (GridShift.inj t)

lemma mem (t : Grid) (x : Blk) (X : Finset Blk) : translateBlock t x ∈ tr t X ↔ x ∈ X := by
  simp [tr,mem_image,(GridShift.inj t).eq_iff]

lemma level (t : Grid) (hx : ∀ x ∈ X, x.lev = i) : ∀ y ∈ tr t X, y.lev = i := by
  intro y hy
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hy
  exact hx x hx'

lemma touch (hL : 0 < L) (t : Grid) (hx : ∀ x ∈ X, x.lev = i) :
    ∀ x ∈ X, ∀ y ∈ X, Tch L (translateBlock t x) (translateBlock t y) ↔ Tch L x y := by
  intro x h y h'
  rw [show x = ⟨i,x.pos⟩ from Blk.ext (hx _ h) rfl,
    show y = ⟨i,y.pos⟩ from Blk.ext (hx _ h') rfl]
  simp only [translateBlock,tch_same hL,Lattice.Touch,Pi.add_apply,add_sub_add_right_eq_sub]

lemma poly (hL : 0 < L) (t : Grid) : IsPoly L i (tr t X) ↔ IsPoly L i X := by
  constructor
  · intro hy
    have hx : ∀ x ∈ X, x.lev = i := fun x h => hy.2 (translateBlock t x) ((mem t x X).mpr h)
    exact ⟨(Reindex.conn (GridShift.inj t) (touch hL t hx)).mp hy.1,hx⟩
  · intro hx
    exact ⟨(Reindex.conn (GridShift.inj t) (touch hL t hx.2)).mpr hx.1,level t hx.2⟩

lemma nb_map (t : Grid) (Z : Finset Blk) : nb (tr t Z) = tr t (nb Z) := by
  ext l
  obtain ⟨x,rfl⟩ := (blockTranslation t).surjective l
  change translateBlock t x ∈ nb (tr t Z) ↔ translateBlock t x ∈ tr t (nb Z)
  rw [mem]
  simp only [Mirror.in_nb,tr,exists_mem_image,mem_box,translateBlock,Pi.add_apply,
    add_sub_add_right_eq_sub]

lemma kids_map (ho : Odd L) (t : Grid) (hX : ∀ x ∈ X, x.lev = 1) :
    kids L (tr t X) = tr (stretch L t) (kids L X) := by
  ext l
  obtain ⟨x,rfl⟩ := (blockTranslation (stretch L t)).surjective l
  change translateBlock (stretch L t) x ∈ kids L (tr t X) ↔
    translateBlock (stretch L t) x ∈ tr (stretch L t) (kids L X)
  rw [mem,mem_kids ho (i := 0) (level t hX),mem_kids ho (i := 0) hX,translate_up ho.pos,mem]

lemma small_map (ho : Odd L) (t : Grid) (hX : ∀ x ∈ X, x.lev = 1) :
    SmA L (tr t X) = (SmA L X).image (tr t) := by
  unfold SmA tr
  rw [powerset_image,filter_image]
  congr 1
  refine filter_congr fun Y hY => and_congr
    (Reindex.conn (GridShift.inj t) (touch ho.pos t
      (show ∀ y ∈ Y, y.lev = 1 from fun _ hy => hX _ (mem_powerset.mp hY hy)))) ?_
  rw [card_image_of_injective _ (GridShift.inj t)]

lemma noise (M : FluctuationLaw D) (a : E3) (f : Sm → ℂ) :
    (∫ ζ, f ζ ∂M.P) = ∫ ζ, f (shiftSmooth a ζ) ∂M.P := by
  have hp := M.measurePreserving_shiftSmooth a
  have inv (b : E3) (ζ : Sm) : shiftSmooth (-b) (shiftSmooth b ζ) = ζ := by
    ext y
    simp only [shiftSmooth_apply,sub_neg_eq_add,add_sub_cancel_right]
  let E : Sm ≃ᵐ Sm :=
    ⟨⟨shiftSmooth a,shiftSmooth (-a),inv a,fun ζ => by simpa using inv (-a) ζ⟩,
      hp.measurable,(M.measurePreserving_shiftSmooth (-a)).measurable⟩
  nth_rw 1 [← hp.map_eq]
  exact integral_map_equiv E _

lemma fluct_map (ho : Odd L) (M : FluctuationLaw D) (hX : ∀ x ∈ X, x.lev = 1)
    (t : Grid) {v v' : Blk → ℂ} {K K' : Finset Blk → Sm → ℂ} {P P' : Blk → Sm → ℂ}
    (hv : ∀ x, v' (translateBlock (stretch L t) x) = v x)
    (hK : ∀ Y ζ, K' (tr (stretch L t) Y) (shiftSmooth (offset (stretch L t)) ζ) = K Y ζ)
    (hP : ∀ x ζ, P' (translateBlock (stretch L t) x) (shiftSmooth (offset (stretch L t)) ζ) = P x ζ)
    (Y : Finset Blk) :
    fluctStep L M.P (kids L (tr t X)) v' K' P' (tr t Y) =
      fluctStep L M.P (kids L X) v K P Y := by
  have hf := touch ho.pos (stretch L t) (kids_level ho (i := 0) hX)
  have hc : ∀ x ∈ (kids L X).image (up (L := L)), x.lev = 1 := by
    rw [image_kids ho (i := 0) hX]; exact hX
  unfold fluctStep
  rw [kids_map ho t hX]
  erw [Reindex.fluct (GridShift.inj (stretch L t)) (GridShift.inj t)
    (translate_up ho.pos t) hf (touch ho.pos t hc)]
  rw [show v' ∘ translateBlock (stretch L t) = v from funext hv]
  unfold 𝒮 Extraction.act
  refine sum_congr rfl fun S _ => ?_
  unfold wgt
  split_ifs
  · dsimp only
    rw [noise M (offset (stretch L t))]
    simp only [Pi.mul_apply,prod_apply,Function.comp_apply,tr] at *
    simp only [hK,hP]
  · rfl

lemma new_map (t : Grid) (S : Finset (Finset Blk)) (w : Blk → ℂ) (f : Finset Blk → Blk → ℂ) :
    newW w f (S.image (tr t)) ∘ translateBlock t =
      newW (w ∘ translateBlock t) (Reindex.pull (translateBlock t) f) S := by
  funext l
  simp only [Function.comp_apply,newW,filter_image,mem,prod_image (inj t).injOn]
  rfl

lemma extr_map (ho : Odd L) (t : Grid) (hX : ∀ x ∈ X, x.lev = 1) (hz : Z ⊆ X)
    (w : Blk → ℂ) (k : Finset Blk → ℂ) (f g : Finset Blk → Blk → ℂ) :
    extr (Tch L) (tr t X) w k f g (SmA L (tr t X)) (tr t Z) =
      extr (Tch L) X (w ∘ translateBlock t) (k ∘ tr t) (Reindex.pull (translateBlock t) f)
        (Reindex.pull (translateBlock t) g) (SmA L X) Z := by
  let S := (SmA L X).filter (· ⊆ Z)
  have hs : ∀ W ∈ S, W ⊆ Z := fun _ h => (mem_filter.mp h).2
  have ht := touch ho.pos t (show ∀ z ∈ Z, z.lev = 1 from fun z h => hX z (hz h))
  have he : ((SmA L X).image (tr t)).filter (· ⊆ tr t Z) = S.image (tr t) := by
    rw [filter_image]
    exact congrArg _ (filter_congr fun W _ => image_subset_image_iff (GridShift.inj t))
  rw [small_map ho t hX,Reindex.restrict_extract (image_subset_image hz),
    Reindex.restrict_extract hz,he]
  erw [Reindex.extract_image (GridShift.inj t) ht hs,new_map]

lemma finite (ho : Odd L) (M : FluctuationLaw D) (hX : ∀ x ∈ X, x.lev = 1) (hz : Z ⊆ X)
    (t : Grid) {v v' E : Blk → ℂ} {K K' : Finset Blk → Sm → ℂ} {P P' : Blk → Sm → ℂ}
    {F F' : Finset Blk → Blk → ℂ}
    (hv : ∀ x, v' (translateBlock (stretch L t) x) = v x)
    (hK : ∀ Y ζ, K' (tr (stretch L t) Y) (shiftSmooth (offset (stretch L t)) ζ) = K Y ζ)
    (hP : ∀ x ζ, P' (translateBlock (stretch L t) x) (shiftSmooth (offset (stretch L t)) ζ) = P x ζ)
    (hF : ∀ W l, F' (tr t W) (translateBlock t l) = F W l)
    (hE : ∀ l, E (translateBlock t l) = E l) :
    finiteStep L M.P (tr t X) v' K' P' F' E (tr t Z) = finiteStep L M.P X v K P F E Z := by
  have hb : blockedWeight L (kids L (tr t X)) v' ∘ translateBlock t = blockedWeight L (kids L X) v := by
    funext l
    rw [Function.comp_apply,blockedWeight,kids_map ho t hX,translate_fibre ho.pos]
    unfold blockedWeight Extraction.wt
    rw [prod_image (GridShift.inj _).injOn]
    exact prod_congr rfl fun _ _ => hv _
  have hs : fluctStep L M.P (kids L (tr t X)) v' K' P' ∘ tr t =
      fluctStep L M.P (kids L X) v K P := funext (fluct_map ho M hX t hv hK hP)
  unfold finiteStep
  dsimp only
  rw [image_kids ho (i := 0) (level t hX),image_kids ho (i := 0) hX,extr_map ho t hX hz,
    hb,hs,prod_image (GridShift.inj t).injOn]
  unfold Reindex.pull
  simp only [tr] at hF
  simp only [hE,hF]

/-! 半开块上的平移作用与弱导数、粗细层缩放相容。 -/

open private BMS.shift_cb_measurePreserving BMS.bar_translate from ConformalPhi4.BMSExtractionSymmetry
open GridShift (back)

def Rel (t : Grid) (φ : Field σ hσ X) (ψ : Field σ hσ Y) : Prop :=
  ∀ (x : X) (y : Y), y.val = translateBlock t x.val → ∀ a : {a // a ∈ mi σ},
    ((ψ.val.ofLp y).ofLp a : E3 → ℝ) =ᵐ[volume.restrict (cb y.val)]
      fun z => (φ.val.ofLp x).ofLp a (back t z)

lemma preserves (t : Grid) (x y : Blk) (he : y = translateBlock t x) :
    MeasurePreserving (back t) (volume.restrict (cb y)) (volume.restrict (cb x)) := by
  subst y
  exact BMS.shift_cb_measurePreserving t x

lemma pull_cb {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (t : Grid) (x : Blk)
    (f : E3 → E) : (∫ z in cb x, f z) =
      ∫ z in cb (translateBlock t x), f (back t z) := by
  rw [← (preserves t x _ rfl).map_eq]
  exact integral_map_equiv (back t) _

namespace Rel
variable {φ : Field σ hσ X} {ψ : Field σ hσ Y}

lemma related (h : Rel t φ ψ) : RelatedFields (translateBlock t) (back t) (fun _ => 1) φ ψ := by
  intro x hx a
  simp only [one_mul]
  exact h x ⟨_,hx⟩ rfl a

lemma of_related (h : RelatedFields (translateBlock t) (back t) (fun _ => 1) φ ψ) : Rel t φ ψ := by
  rintro x ⟨y,hy⟩ rfl a
  simpa only [one_mul] using h x hy a

lemma smooth (t : Grid) (X Y : Finset Blk) (ζ : Sm) :
    Rel t (restrictSmooth σ hσ X ζ) (restrictSmooth σ hσ Y (shiftSmooth (offset t) ζ)) := by
  intro x y he a
  refine (smoothL2_ae y.val (pa a.val (shiftSmooth (offset t) ζ))).trans ?_
  rw [pa_shiftSmooth]
  exact ((preserves t _ _ he).quasiMeasurePreserving.ae_eq
    (smoothL2_ae x.val (pa a.val ζ))).symm

lemma restrict {W : Finset Blk} (h : Rel t φ ψ) (hx : Z ⊆ X) (hy : W ⊆ Y) :
    Rel t (restrictField hx φ) (restrictField hy ψ) :=
  fun z w he a => h ⟨_,hx z.property⟩ ⟨_,hy w.property⟩ he a

lemma add {φ' : Field σ hσ X} {ψ' : Field σ hσ Y}
    (h : Rel t φ ψ) (h' : Rel t φ' ψ') : Rel t (φ+φ') (ψ+ψ') := by
  intro x y he a
  let u := (ψ.val.ofLp y).ofLp a
  let v := (ψ'.val.ofLp y).ofLp a
  let r := (φ.val.ofLp x).ofLp a
  let s := (φ'.val.ofLp x).ofLp a
  change (u+v : BlockL2 y.val) =ᵐ[volume.restrict (cb y.val)]
    fun z => (r+s : BlockL2 x.val) (back t z)
  exact (Lp.coeFn_add _ _).trans (((h x y he a).add (h' x y he a)).trans
    ((preserves t _ _ he).quasiMeasurePreserving.ae_eq (Lp.coeFn_add r s)).symm)

lemma back_scale (ho : Odd L) (t : Grid) (z : E3) :
    back t ((L:ℝ)⁻¹ • z) = (L:ℝ)⁻¹ • back (stretch L t) z := by
  have h : (L:ℝ) ≠ 0 := by exact_mod_cast ho.pos.ne'
  ext j
  change (L:ℝ)⁻¹ * z j - (t j:ℝ) = (L:ℝ)⁻¹ * (z j - ((t j * (L:ℤ) : ℤ):ℝ))
  push_cast
  field_simp

lemma shrink {W : Finset Blk} (h : Rel t φ ψ) (ho : Odd L) (d : ℝ)
    (hx : ∀ x ∈ Z, up (L := L) x ∈ X) (hy : ∀ x ∈ W, up (L := L) x ∈ Y) :
    Rel (stretch L t) (shrinkField ho d hx φ) (shrinkField ho d hy ψ) := by
  intro z w he a
  have hu : up (L := L) w.val = translateBlock t (up (L := L) z.val) := by
    rw [he,translate_up ho.pos]
  have hr := h ⟨_,hx _ z.property⟩ ⟨_,hy _ w.property⟩ hu a
  filter_upwards [Mirror.Rel.shrink_coord (φ := ψ) ho d hy w a,
    (preserves _ _ _ he).quasiMeasurePreserving.ae_eq (Mirror.Rel.shrink_coord (φ := φ) ho d hx z a),
    (shrink_qmp ho w.val).ae_eq hr] with r h₁ h₂ h₃
  simp only [Function.comp_apply] at h₂ h₃
  rw [h₁,h₂,h₃,back_scale ho]

lemma potential_eq (h : Rel t φ ψ) (he : Y = tr t X) (g m : ℂ) (b : ℝ) :
    potential Set.univ g m b ψ = potential Set.univ g m b φ := by
  subst Y
  exact GridShift.potential_eq h.related g m b

lemma trace (h : Rel t φ ψ) (x : X) (y : Y) (he : y.val = translateBlock t x.val)
    (a : {a // a ∈ mi 2}) : fieldTrace ψ y a =ᵐ[volume.restrict (cb y.val)]
      fun z => fieldTrace φ x a (back t z) := by
  let b : {a // a ∈ mi σ} := ⟨a.val,mem_mi.mpr ((mem_mi.mp a.property).trans hσ)⟩
  exact ((fieldHasTraces ψ).1 y a).2.trans ((h x y he b).trans
    ((preserves t _ _ he).quasiMeasurePreserving.ae_eq ((fieldHasTraces φ).1 x a).2).symm)

end Rel

open MeasureTheory.Measure in
lemma Q_eq (hL : 0 < L) {φ : V} {ψ : Field σ hσ (tr t X)} (h : Rel t φ ψ)
    (i : ℕ) (g : ℂ) (C : E3 → ℝ) (w : WeightedKernels) :
    localQ L i g C w ψ = localQ L i g C w φ := by
  simp only [localQ,poly hL]
  split_ifs
  swap
  · rfl
  congr 1
  rw [← (GridShift.pair_mp t X).map_eq,integral_map_equiv]
  apply integral_congr_ae
  have hval := GridShift.value h.related
  have hf : ∀ᵐ z ∂(volume : Measure (E3 × E3)), fieldValue ψ z.1 =
      fieldValue φ (back t z.1) := by
    rw [volume_eq_prod]; exact quasiMeasurePreserving_fst.ae_eq hval
  have hs : ∀ᵐ z ∂(volume : Measure (E3 × E3)), fieldValue ψ z.2 =
      fieldValue φ (back t z.2) := by
    rw [volume_eq_prod]; exact quasiMeasurePreserving_snd.ae_eq hval
  filter_upwards [ae_restrict_of_ae hf,ae_restrict_of_ae hs] with z h₁ h₂
  have he : back t z.1 - back t z.2 = z.1-z.2 := sub_sub_sub_cancel_right _ _ _
  simp only [show GridShift.pair t z = (back t z.1,back t z.2) from rfl,h₁,h₂,he]

lemma stepK_eq (hL : 0 < L) (hs : SupportedOnPolymers L 0 u.R) (hu : RemainderSymmetry L 0 u.R)
    {φ : V} {ψ : Field σ hσ (tr t X)} (h : Rel t φ ψ) (C : E3 → ℝ) :
    stepInputK L 0 C u (tr t X) ψ = stepInputK L 0 C u X φ := by
  by_cases hx : IsPoly L 0 X
  · rw [stepInputK,stepInputK,Q_eq hL h,h.potential_eq rfl,hu.translation X hx t _ _ h.related]
  rw [stepInputK_supported _ hs _ (mt (poly hL t).mp hx),stepInputK_supported _ hs _ hx]

lemma parent_mem (ho : Odd L) (t : Grid) (Z : Finset Blk) (l : Blk) :
    up (L := L) (translateBlock (stretch L t) l) ∈ tr t Z ↔ up (L := L) l ∈ Z := by
  rw [translate_up ho.pos,mem]

variable {φ : Field σ hσ Z} {ψ : Field σ hσ (tr t Z)}

lemma fine_weight (h : Rel t φ ψ) (ho : Odd L) (ε : ℝ) (D : Cov) (g m : ℂ) (x : Blk) :
    fineWeight ho ε D g m ψ (translateBlock (stretch L t) x) = fineWeight ho ε D g m φ x := by
  unfold fineWeight
  by_cases hx : up (L := L) x ∈ Z
  · have hx' := (parent_mem ho t Z x).mpr hx
    rw [dif_pos hx',dif_pos hx]
    exact congrArg (fun w => Complex.exp (-w)) ((h.shrink ho (scalingDimension ε)
      (Z := {x}) (fun _ hy => (mem_singleton.mp hy).symm ▸ hx)
      (W := {translateBlock (stretch L t) x}) (fun _ hy => (mem_singleton.mp hy).symm ▸ hx')).potential_eq
        (image_singleton ..).symm _ _ _)
  · rw [dif_neg (mt (parent_mem ho t Z x).mp hx),dif_neg hx]

lemma fine_input (h : Rel t φ ψ) (ho : Odd L) (ε : ℝ) (D : Cov)
    (hs : SupportedOnPolymers L 0 u.R) (hu : RemainderSymmetry L 0 u.R) (X : Finset Blk) (ζ : Sm) :
    fineK ho ε D u ψ (tr (stretch L t) X) (shiftSmooth (offset (stretch L t)) ζ) =
      fineK ho ε D u φ X ζ := by
  unfold fineK
  have he : (∀ x ∈ tr (stretch L t) X, up (L := L) x ∈ tr t Z) ↔
      (∀ x ∈ X, up (L := L) x ∈ Z) := by
    simp only [tr,forall_mem_image,parent_mem ho]
  by_cases hx : ∀ x ∈ X, up (L := L) x ∈ Z
  · rw [dif_pos (he.mpr hx),dif_pos hx]
    exact stepK_eq ho.pos hs hu ((Rel.smooth _ _ _ ζ).add (h.shrink ho _ hx (he.mpr hx))) _
  · rw [dif_neg (mt he.mp hx),dif_neg hx]

lemma fine_P (h : Rel t φ ψ) (ho : Odd L) (ε : ℝ) (D : Cov) (g m : ℂ) (x : Blk) (ζ : Sm) :
    fineDifference ho ε D g m ψ (translateBlock (stretch L t) x) (shiftSmooth (offset (stretch L t)) ζ) =
      fineDifference ho ε D g m φ x ζ := by
  unfold fineDifference
  by_cases hx : up (L := L) x ∈ Z
  · have hx' := (parent_mem ho t Z x).mpr hx
    rw [dif_pos hx',dif_pos hx,localP,localP]
    have hr := h.shrink ho (scalingDimension ε)
      (Z := {x}) (fun _ hy => (mem_singleton.mp hy).symm ▸ hx)
      (W := {translateBlock (stretch L t) x}) (fun _ hy => (mem_singleton.mp hy).symm ▸ hx')
    have he : {translateBlock (stretch L t) x} = tr (stretch L t) {x} := (image_singleton ..).symm
    rw [((Rel.smooth _ _ _ ζ).add hr).potential_eq he,hr.potential_eq he]
  · rw [dif_neg (mt (parent_mem ho t Z x).mp hx),dif_neg hx]

/-! 平移抽取系数。重心也移动 `t`，故中心化坐标和常数探针
在平移后给出相同的一元平均函数。 -/

lemma coef (M : FluctuationLaw D) (hs : RemainderSymmetry L 0 u.R)
    (t : Grid) (hx : IsPoly L 0 X) :
    stepRCoef L ε D.cov M.P u (tr t X) = stepRCoef L ε D.cov M.P u X := by
  let Y := tr t X
  let T := shiftSmooth (offset t)
  have line (f f' : Sm) (he : T f = f') :
      (fun r : ℝ => averagedR M.P (restrictSmooth σ hσ Y) (u.R Y) (r • restrictSmooth σ hσ Y f')) =
      (fun r : ℝ => averagedR M.P (restrictSmooth σ hσ X) (u.R X) (r • restrictSmooth σ hσ X f)) := by
    subst f'
    funext r
    rw [averagedR,averagedR,noise M (offset t)]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    dsimp only
    rw [← map_smul,← map_smul,← map_add,← map_add]
    have h : shiftSmooth (offset t) ζ + r • T f = T (ζ+r • f) := by ext z; rfl
    rw [h]
    exact hs.translation X hx t _ _ (Rel.smooth t X Y _).related
  have hone : T (cst 1) = cst 1 := by ext z; rfl
  have hc (j : Fin 3) : T (crdF j (bar X j)) = crdF j (bar Y j) := by
    ext z
    change z j - (t j:ℝ) - bar X j = z j - bar Y j
    rw [BMS.bar_translate t hx.1.1]
    ring
  have hb (j : Fin 3) : T (cst 1 + crdF j (bar X j)) = cst 1 + crdF j (bar Y j) := by
    rw [← hone,← hc j]
    ext z; rfl
  have hcard : Y.card = X.card := card_image_of_injective X (GridShift.inj t)
  have h₁ := line _ _ hone
  have h₂ (j) := line _ _ (hc j)
  have h₃ (j) := line _ _ (hb j)
  change stepRCoef L ε D.cov M.P u Y = _
  simp only [stepRCoef,extractR,← map_add,hcard,h₁,h₂,h₃]

lemma shift_sum (ho : Odd L) (M : FluctuationLaw D) (hu : RemainderSymmetry L 0 u.R)
    (t : Grid) (W : Finset Blk) (l : Blk)
    (F G : (Fin 6 → ℂ) → Blk → ℂ)
    (he : ∀ r x, up (L := L) x = l → F r (translateBlock (stretch L t) x) = G r x) :
    let a := stepRCoef L ε D.cov M.P u
    (∑ Y ∈ FSp.clos L (tr t W),
      ∑ x ∈ Y.filter (fun x => up (L := L) x = translateBlock t l), F (a Y) x) =
      ∑ Y ∈ FSp.clos L W, ∑ x ∈ Y.filter (fun x => up (L := L) x = l), G (a Y) x := by
  intro a
  rw [translate_clos ho,sum_image (inj (stretch L t)).injOn]
  refine sum_congr rfl fun Y hY => ?_
  have eq : a (tr (stretch L t) Y) = a Y := coef M hu _ (mem_filter.mp hY).2.1
  rw [translate_fibre ho.pos,sum_image (GridShift.inj _).injOn,eq]
  exact sum_congr rfl fun x hx => he _ x (mem_filter.mp hx).2

lemma shift_F₀ (ho : Odd L) (M : FluctuationLaw D) (hu : RemainderSymmetry L 0 u.R)
    (t : Grid) (W : Finset Blk) (l : Blk) :
    stepF₀ L ε D.cov M.P u (tr t W) (translateBlock t l) = stepF₀ L ε D.cov M.P u W l := by
  unfold stepF₀ extractF₀
  rw [translate_block_int t l (fun y _ => translate_section t L (scalingDimension ε) D.cov 4 W y)]
  exact congrArg (_ + ·) (shift_sum ho M hu t W l
    (fun r _ => wickConstant ((L:ℝ)^(-(2*scalingDimension ε))*D.cov.Cp 0) r)
    (fun r _ => wickConstant ((L:ℝ)^(-(2*scalingDimension ε))*D.cov.Cp 0) r)
    (fun _ _ _ => rfl))

lemma section_eq (t : Grid) (L : ℕ) (d : ℝ) (C : Cov) (j : ℕ) (W : Finset Blk) (x : E3) :
    covarianceSection L d C j (tr t W) x = covarianceSection L d C j W (back t x) := by
  have h := translate_section t L d C j W (back t x)
  rwa [show back t x + offset t = x from sub_add_cancel ..] at h

section Single
variable {a : Field σ hσ {l}} {b : Field σ hσ {translateBlock t l}}

lemma value_eq (h : Rel t a b) :
    blockValue b =ᵐ[volume.restrict (cb (translateBlock t l))] fun z => blockValue a (back t z) :=
  h.trace ⟨_,mem_singleton_self _⟩ ⟨_,mem_singleton_self _⟩ rfl _

lemma partial_eq (h : Rel t a b) (j : Fin 3) :
    blockPartial b j =ᵐ[volume.restrict (cb (translateBlock t l))]
      fun z => blockPartial a j (back t z) :=
  h.trace ⟨_,mem_singleton_self _⟩ ⟨_,mem_singleton_self _⟩ rfl (Spatial.first j)

lemma shift_Q (h : Rel t a b) (L : ℕ) (d : ℝ) (C : Cov) (g : ℂ) (W : Finset Blk) :
    extractQ L d C g (tr t W) b = extractQ L d C g W a := by
  unfold extractQ
  rw [pull_cb t l]
  refine congrArg (g^2 * ·) (integral_congr_ae ?_)
  filter_upwards [value_eq h] with z hz
  simp only [hz,section_eq]

lemma shift_R (ho : Odd L) (h : Rel t a b) (d : ℝ) (r : Fin 6 → ℂ) (x : Blk)
    (hx : up (L := L) x = l) :
    rTerm L d b r (translateBlock (stretch L t) x) = rTerm L d a r x := by
  have he : up (L := L) (translateBlock (stretch L t) x) = translateBlock t l := by
    rw [translate_up ho.pos,hx]
  have ht : Measure.QuasiMeasurePreserving (fun z : E3 => (L:ℝ)⁻¹ • z)
      (volume.restrict (cb (translateBlock (stretch L t) x))) (volume.restrict (cb (translateBlock t l))) := by
    rw [← he]; exact shrink_qmp ho _
  unfold rTerm
  rw [pull_cb (stretch L t) x]
  apply integral_congr_ae
  have hp := ae_all_iff.mpr (fun j => ht.ae_eq (partial_eq h j))
  filter_upwards [ht.ae_eq (value_eq h),hp] with z hz hz'
  simp only [Function.comp_apply,Rel.back_scale ho] at hz hz'
  simp only [hz,hz']

lemma shift_F₁ (ho : Odd L) (M : FluctuationLaw D) (hu : RemainderSymmetry L 0 u.R)
    (h : Rel t a b) (W : Finset Blk) :
    stepF₁ L ε D.cov M.P u (tr t W) (translateBlock t l) b = stepF₁ L ε D.cov M.P u W l a := by
  have hf := shift_F₀ ho M hu t W l
  unfold stepF₀ at hf
  unfold stepF₁ extractF₁
  rw [hf,shift_Q h]
  exact congrArg (fun z => _ + z - _) (shift_sum ho M hu t W l
    (rTerm L (scalingDimension ε) b) (rTerm L (scalingDimension ε) a)
    (shift_R ho h _))

end Single

lemma translated_K (ho : Odd L) (M : FluctuationLaw D)
    (hs : SupportedOnPolymers L 0 u.R) (hu : RemainderSymmetry L 0 u.R)
    (hz : IsPoly L 1 Z) (h : Rel t φ ψ) :
    concreteK L ho (scalingDimension ε) D.cov M.P id u (tr t Z) ψ =
      concreteK L ho (scalingDimension ε) D.cov M.P id u Z φ := by
  rw [display ho _ _ _ u ((poly ho.pos t).mpr hz),display ho _ _ _ u hz,nb_map]
  refine finite ho M (nb_lev hz.2) (self_nb _) t (fine_weight h ho _ _ _ _)
    (fine_input h ho ε _ hs hu) (fine_P h ho _ _ _ _) ?_ ?_
  · intro W l
    unfold mark
    by_cases hl : l ∈ Z
    · have hl' := (mem t l Z).mpr hl
      rw [dif_pos hl,dif_pos hl',shift_F₀ ho M hu]
      exact congrArg (_ + ·) (shift_F₁ ho M hu
        (h.restrict (singleton_subset_iff.mpr hl) (singleton_subset_iff.mpr hl')) W)
    · rw [dif_neg hl,dif_neg (mt (mem t l Z).mp hl)]
  · intro l
    rw [vac,vac,← sm_translate ho.pos,sum_image (inj t).injOn]
    exact sum_congr rfl fun W _ => shift_F₀ ho M hu t W l

lemma translated (ho : Odd L) (M : FluctuationLaw D)
    (hs : SupportedOnPolymers L 0 u.R) (hu : RemainderSymmetry L 0 u.R)
    (v : WeightedKernels) (hz : IsPoly L 1 Z)
    (h : RelatedFields (translateBlock t) (back t) (fun _ => 1) φ ψ) :
    (concreteStep L ho (scalingDimension ε) D.cov M.P id v u).R (tr t Z) ψ =
      (concreteStep L ho (scalingDimension ε) D.cov M.P id v u).R Z φ := by
  have hr := Rel.of_related h
  simp only [concreteStep,translated_K ho M hs hu hz hr,Q_eq ho.pos hr,hr.potential_eq rfl]

end Move
end StepReg

open StepReg in
/-- B12：一次具体更新保持 `n` 阶活动度类、场的偶性、空间平移与反射对称性，
并将实输入送入实输出。 -/
theorem step_regular {n σ L : ℕ} {hσ : 2 ≤ σ}
    {K₁ K₀ Kᵥ Cₗ A κ κ' c γK ε gbar p η : ℝ}
    {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D}
    (hn : 9 ≤ n) (hs : 4 ≤ σ) (hL : Odd L) (hbig : 180 ≤ L) (h₁ : 0 < K₁)
    (ha : 0 < A) (hk : 0 < κ) (hk' : κ' ∈ Set.Ioc 0 κ)
    (hb : 10*κ ≤ GaussianSquare.budget K₁ σ) (hc : 0 < c)
    (he : ε ∈ Set.Ioc (0:ℝ) (1/5)) (hd : gbar ∈ Set.Ioc (0:ℝ) 1)
    (H : LocalEstimates n K₁ K₀ Kᵥ Cₗ A κ κ' c (1/8) γK σ L hσ ε gbar p D M) :
    ∀ (δ : ℝ) (u : StepInput σ hσ) (v : WeightedKernels), 0 ≤ δ → δ ≤ 1 / 6 →
    InStepRange n L A A κ c ε gbar δ η u → CovarianceKernels L ε D.cov v →
    let u' := concreteStep L hL (scalingDimension ε) D.cov M.P id v u
    (∀ X, IsPoly L 1 X → ∃ K : Activity n σ hσ X, K.toFun = u'.R X) ∧
      RemainderSymmetry L 1 u'.R ∧ (RealInput L 0 u → RealInput L 1 u') := by
  intro δ u v hδ hδ' hu hv
  have hl : 1 ≤ L := by omega
  refine ⟨fun _ hz => step_reg hs hL h₁ ha hk hk' hb hc he hd H hδ hδ' hu v hz,
    ⟨fun _ hz => StepReg.even hL M hu.support hu.symmetry v hz,?_,
      fun _ hz i => reflected hL M hu.support hu.symmetry v hz i
        (fun _ hx => StepReg.jet_rule hn hl H hu i hx)⟩,real_step hL M hu.support hv⟩
  intro Z hz t φ ψ h
  exact Move.translated hL M hu.support hu.symmetry v hz (t := t) (φ := φ) (ψ := ψ) h

end
end ConformalPhi4.BMS.Order
