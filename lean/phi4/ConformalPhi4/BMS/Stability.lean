import ConformalPhi4.BMS.Coefficients
import ConformalPhi4.BMS.Local
import ConformalPhi4.BMS.FluctuationIntegral

/-! 附录 A，实际抽取的稳定性。分别保留 Q、R 两部分的阶数，以便在复参数
`λ` 上使用同一稳定性界。 -/

open MeasureTheory Filter Topology Finset
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Order
open Flow Flow.FC Tiling Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

namespace Stability
open QEstimate Readout CubeSobolev
open private PotentialEstimate.coeff PotentialEstimate.exp_jet PotentialEstimate.stable_radius
  PotentialEstimate.scale PotentialEstimate.scale_one PotentialEstimate.quartic_nonneg
  from ConformalPhi4.BMS.Potential
open private PEstimate.fourth PEstimate.fourth_eq PEstimate.fourth_zero PEstimate.value_cont
  from ConformalPhi4.BMS.PBound

attribute [local irreducible] Readout.count
variable {n σ L : ℕ} {hσ : 2 ≤ σ} {l x : Blk}
    {K₁ K₀ Kᵥ Cₗ A κ κ' c cmin γK ε d p δ η h C B : ℝ}
    {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D}
local notation "V" => Field σ hσ (Singleton.singleton l)
local notation "q" => directionNorm σ hσ (Singleton.singleton l)

section Algebra
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Seminorm ℝ E} {y : E} {f g : E → ℂ}

lemma mul (hf : Jets P y h n A f) (hg : Jets P y h n B g) :
    Jets P y h n (2^n * (A*B)) (fun u => f u * g u) :=
  Jets.bilinear (ContinuousLinearMap.mul ℝ ℂ) (fun u v => (norm_mul u v).le) hf hg

lemma times (hf : Jets P y h n A f) {z : ℂ} (hz : ‖z‖ ≤ B) :
    Jets P y h n (B*A) (fun u => z * f u) :=
  hf.post (ContinuousLinearMap.mul ℝ ℂ z) ((norm_nonneg _).trans hz)
    fun t => (norm_mul z t).trans_le (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

lemma sum_jets {ι : Type} (s : Finset ι) {F : ι → E → ℂ}
    (hu : ∀ i ∈ s, Jets P y h n A (F i)) :
    Jets P y h n (s.card * A) (fun x => ∑ i ∈ s, F i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, card_empty, Nat.cast_zero, zero_mul]; exact Jets.const _ (by simp)
  | @insert i s hi ih =>
    simp only [sum_insert hi, card_insert_of_notMem hi, Nat.cast_succ]
    exact ((hu i (mem_insert_self ..)).add (ih fun j hj => hu _ (mem_insert_of_mem hj))).mono
      (le_of_eq (by ring))

lemma pow_two (hf : Jets P y h n A f) :
    Jets P y h n (2^n * A^2) (fun u => f u ^ 2) := by
  simpa only [sq] using mul hf hf

lemma pow_four (hf : Jets P y h n A f) :
    Jets P y h n ((2^n)^3 * A^4) (fun u => f u ^ 4) := by
  have he := pow_two (pow_two hf)
  rw [show (fun u => (f u ^ 2) ^ 2) = (fun u => f u ^ 4) by funext; ring] at he
  exact he.mono (le_of_eq (by ring))

lemma exp_bound (hh : 0 ≤ h) (hf : Jets P y h n A f) :
    (∑ j ∈ range (n+1), ENNReal.ofReal (h ^ j / j.factorial) *
      jetCoeff P (fun v => Complex.exp (f v)) y j) ≤
      ENNReal.ofReal (Real.exp ((1 + n * (2:ℝ)^n)*A)) := by
  refine (PotentialEstimate.exp_jet (p := P) (x := y) hh hf.nn hf.smooth ?_).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  · intro j _ hj
    unfold PotentialEstimate.coeff jetCoeff sharp
    rw [ENNReal.mul_iSup]
    refine iSup_le fun v => ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hh _)]
    apply ENNReal.ofReal_le_ofReal
    have hv (i) : P (h • (v i).val) ≤ h := by
      rw [map_smul_eq_mul,Real.norm_of_nonneg hh]
      exact mul_le_of_le_one_right hh (v i).property
    have he := hf.bound j hj _ hv
    rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => h) (fun i => (v i).val),
      prod_const, card_univ, Fintype.card_fin, norm_smul, Real.norm_of_nonneg (pow_nonneg hh _)] at he
    exact he
  · linarith only [(Complex.re_le_norm _).trans hf.eval]

end Algebra

/-- 单个块的射流界。四次场值保留在积分号内，一阶偏导数由正阶能量控制。 -/
def envelope (C h : ℝ) (φ : V) (y : E3) :=
  1 + h^4 + C * gradientEnergy φ + blockValue φ y ^ 4

def budget (C h : ℝ) (φ : V) :=
  1 + h^4 + C * gradientEnergy φ + quarticOn Set.univ φ

lemma budget_pos (hC : 0 ≤ C) (φ : V) : 0 < budget C h φ := by
  have := gradient_nn φ
  have := PotentialEstimate.quartic_nonneg Set.univ φ
  unfold budget
  positivity

lemma budget_zero : budget C h (0 : V) = 1 + h^4 := by
  have hq : quarticOn Set.univ (0 : V) = 0 := PEstimate.fourth_zero
  simp [budget, hq, gradientEnergy]

lemma env_one (hC : 0 ≤ C) (φ : V) (y : E3) : 1 ≤ envelope C h φ y := by
  have := gradient_nn φ
  unfold envelope
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_trans
    (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))

lemma value_jets (T : TraceBound σ hσ {l}) {y : E3} (hy : y ∈ cube l.pos)
    (φ : V) (a : {a // a ∈ mi 2}) {t : ℝ} (ht : |t| ≤ 1) :
    let u := fun ψ : V => fieldTrace ψ ⟨l,mem_singleton_self l⟩ a y
    Jets q φ h n (max 1 (max h |u φ|)) (fun ψ => ((t * u ψ : ℝ) : ℂ)) := by
  intro u
  obtain ⟨K,hK,hb⟩ := T
  let J : V →ₗ[ℝ] ℝ := {
    toFun := u
    map_add' := fun ψ χ => trace_sum ψ χ _ _ hy
    map_smul' := fun c ψ => trace_scale c ψ _ _ hy }
  have hv (ψ : V) : ‖J ψ‖ ≤ q ψ := trace_le_direction ψ _ _ hy
  let A := Complex.ofRealCLM.comp (J.mkContinuous K fun ψ => (hv ψ).trans (hb ψ))
  have hj : Jets q φ h n (max 1 (max h |u φ|)) A := by
    refine Jets.linear _ ?_ fun ψ hψ => ?_
    · change ‖(u φ : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_max_of_le_right (le_max_right _ _)
    · change ‖(J ψ : ℂ)‖ ≤ _
      rw [Complex.norm_real]
      exact (hv ψ).trans (hψ.trans (le_max_of_le_right (le_max_left _ _)))
  simp only [Complex.ofReal_mul]
  exact (times hj (z := (t:ℂ)) (by simpa only [Complex.norm_real,Real.norm_eq_abs] using ht :
    ‖(t:ℂ)‖ ≤ 1)).mono (one_mul _).le

def size (h : ℝ) (φ : V) (y : E3) := max 1 (max h |blockValue φ y|)

lemma size_one (h : ℝ) (φ : V) (y : E3) : 1 ≤ size h φ y := le_max_left ..

lemma size_four (hC : 0 ≤ C) (φ : V) (y : E3) :
    size h φ y ^ 4 ≤ envelope C h φ y := by
  have hG := mul_nonneg hC (gradient_nn φ)
  have hz : |blockValue φ y|^4 = blockValue φ y ^ 4 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, sq_abs, pow_mul]
  unfold size envelope
  have h4 : 0 ≤ h^4 := by positivity
  have hy : 0 ≤ blockValue φ y^4 := by positivity
  rcases max_choice (1:ℝ) (max h |blockValue φ y|) with e|e
  · rw [e, one_pow]; linarith
  rw [e]
  rcases max_choice h |blockValue φ y| with e|e
  · rw [e]; linarith
  rw [e,hz]; linarith

def Sob (σ : ℕ) (hσ : 2 ≤ σ) (C : ℝ) : Prop :=
  ∀ {l : Blk} (φ : Field σ hσ {l}) (j : Fin 3) (y : E3), y ∈ cube l.pos →
    |blockPartial φ j y| ^ 2 ≤ C * gradientEnergy φ

lemma sob_exists (hs : 4 ≤ σ) : ∃ C > 0, Sob σ ((by decide : 2 ≤ 4).trans hs) C := by
  obtain ⟨C,hC,h⟩ := cube_sobolev σ hs
  refine ⟨C,hC,?_⟩
  intro l φ j y hy
  have hj : (Pi.single j 1 : MultiIndex) ≠ 0 := by
    intro he
    simpa using congrFun he j
  simpa only [blockPartial, if_neg hj, zero_add] using
    h φ ⟨l,mem_singleton_self l⟩ ⟨Pi.single j 1,mem_mi.mpr (by fin_cases j <;> simp)⟩ y hy

lemma size_mix (hC : 0 ≤ C) (hb : Sob σ hσ C) (φ : V) (j : Fin 3)
    {y : E3} (hy : y ∈ cube l.pos) :
    size h φ y * max 1 (max h |blockPartial φ j y|) ≤ envelope C h φ y := by
  have hv : size h φ y ^ 2 ≤ envelope C h φ y :=
    (pow_le_pow_right₀ (size_one h φ y) (by decide : 2 ≤ 4)).trans (size_four hC φ y)
  have hw : max 1 (max h |blockPartial φ j y|) ^ 2 ≤ envelope C h φ y := by
    rcases max_choice (1:ℝ) (max h |blockPartial φ j y|) with e|e
    · rw [e, one_pow]; exact env_one hC φ y
    rw [e]
    rcases max_choice h |blockPartial φ j y| with e'|e'
    · rw [e']
      have h1 : 1 ≤ h := by rw [← e', ← e]; exact le_max_left ..
      exact (pow_le_pow_left₀ (zero_le_one.trans h1) (le_max_of_le_right (le_max_left _ _)) 2).trans hv
    rw [e']
    exact (hb φ j y hy).trans (le_add_of_le_of_nonneg
      (le_add_of_nonneg_left (by positivity)) (by positivity))
  nlinarith only [hv, hw, sq_nonneg (size h φ y - max 1 (max h |blockPartial φ j y|))]

lemma env_cont (φ : V) : ContinuousOn (envelope C h φ) (cube l.pos) :=
  continuousOn_const.add ((PEstimate.value_cont φ).pow 4)

lemma env_int (φ : V) : IntegrableOn (envelope C h φ) (cb l) :=
  ((env_cont φ).integrableOn_compact (cube_compact _)).mono_set cb_sub_cube

lemma env_total (φ : V) : (∫ y in cb l, envelope C h φ y) = budget C h φ := by
  have hi : IntegrableOn (fun y => blockValue φ y ^ 4) (cb l) :=
    (((PEstimate.value_cont φ).pow 4).integrableOn_compact
    (cube_compact _)).mono_set cb_sub_cube
  unfold envelope
  rw [integral_add (integrable_const _) hi, setIntegral_const, measureReal_def, cb_vol,
    ENNReal.toReal_one, one_smul, ← PEstimate.fourth_eq]
  rfl

lemma env_shrink (ho : Odd L) (hx : up (L := L) x = l) (hC : 0 ≤ C) (φ : V) :
    (∫ y in cb x, envelope C h φ ((L : ℝ)⁻¹ • y)) ≤ (L:ℝ)^3 * budget C h φ := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  rw [Measure.setIntegral_comp_smul_of_pos (volume : Measure E3) _ _ (inv_pos.mpr hp),
    ← env_total]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, inv_pow, inv_inv, smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact setIntegral_mono_set (env_int φ)
    (ae_of_all _ fun y => zero_le_one.trans (env_one hC φ y)) (Filter.Eventually.of_forall
      (show (L : ℝ)⁻¹ • cb x ⊆ cb l by rw [← hx]; exact shrink_cb ho x))

/-! 对积分先作弱微分，再积分逐点的射流界。邻域支配只用于交换微分，
最终界保留四次积分，避免出现梯度能量的平方。 -/

lemma integral_jets (T : TraceBound σ hσ {l}) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (u : E3 → E3) (hc : Continuous u) (hu : ∀ y ∈ cb x, u y ∈ cube l.pos)
    (F : E3 → V → ℂ) (hm : ∀ ψ, AEStronglyMeasurable (fun y => F y ψ) (volume.restrict (cb x)))
    (hp : ∀ y ∈ cb x, ∀ (ψ : V) (r : ℝ), 0 < r →
      Jets q ψ r n (B * envelope C r ψ (u y)) (F y))
    (hh : 0 < h) (φ : V) :
    Jets q φ h n (B * ∫ y in cb x, envelope C h φ (u y)) (fun ψ => ∫ y in cb x, F y ψ) := by
  let G := fun y => if y ∈ cb x then F y else fun _ => 0
  have eq (ψ : V) : (fun y => G y ψ) =ᵐ[volume.restrict (cb x)] (fun y => F y ψ) := by
    filter_upwards [ae_restrict_mem (cb_meas x)] with y hy
    simp only [G, if_pos hy]
  have hs : Fluct.WeakJets (volume.restrict (cb x)) n G := by
    apply Fluct.weak_of_jet T one_pos _ (fun ψ => (hm ψ).congr (eq ψ).symm)
    · intro ψ
      obtain ⟨D,hD,hd⟩ := T
      obtain ⟨A,_,ha⟩ := largeReg_locally_bounded (κ := 1) zero_le_one ψ
      let U := D * (‖ψ‖ + 1)
      let b := 2 + C * |Real.log A| + U ^ 4
      have hb : 0 ≤ b := by unfold b; positivity
      have ht : ∀ᶠ χ in 𝓝 ψ, largeReg 1 χ ≤ A ∧ ‖χ‖ ≤ ‖ψ‖ + 1 :=
        ha.and (continuous_norm.continuousAt.eventually (ge_mem_nhds (lt_add_one _)))
      refine ⟨_,ht,fun _ => ((n:ℝ)+1) * (B*b),integrable_const _,fun _ => by positivity,?_⟩
      intro y χ hχ
      obtain ⟨h₁,h₂⟩ : largeReg 1 χ ≤ A ∧ ‖χ‖ ≤ ‖ψ‖ + 1 := hχ
      by_cases hy : y ∈ cb x
      · have hg : gradientEnergy χ ≤ |Real.log A| := by
          rw [largeReg,one_mul] at h₁
          exact ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h₁)).mpr h₁).trans (le_abs_self _)
        have hv : |blockValue χ (u y)| ≤ U :=
          (trace_le_direction χ _ _ (hu y hy)).trans
            ((hd χ).trans (mul_le_mul_of_nonneg_left h₂ hD))
        have ht' : envelope C 1 χ (u y) ≤ b := by
          have h₄ := pow_le_pow_left₀ (abs_nonneg _) hv 4
          rw [show |blockValue χ (u y)|^4 = blockValue χ (u y)^4 by
            rw [show 4 = 2 * 2 by rfl, pow_mul, sq_abs, pow_mul]] at h₄
          unfold b envelope
          rw [one_pow, one_add_one_eq_two]
          exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg hC)) h₄
        rw [show G y = F y from if_pos hy]
        exact QEstimate.jet_le zero_le_one ((hp y hy χ 1 one_pos).mono
          (mul_le_mul_of_nonneg_left ht' hB))
      · rw [show G y = (fun _ => 0) from if_neg hy, QEstimate.jet_zero]
        exact zero_le
    · intro y
      unfold G
      split
      next hy => exact (hp y hy φ h hh).smooth
      next => exact contDiff_const
  have hI : IntegrableOn (fun y => envelope C h φ (u y)) (cb x) := by
    have he := env_cont (C := C) (h := h) φ
    obtain ⟨z,_,hz⟩ := (cube_compact _).exists_isMaxOn ⟨_,ctr_mem l.pos⟩ he.norm
    refine (integrable_const (‖envelope C h φ z‖ : ℝ)).mono'
      ((he.comp hc.continuousOn hu).aestronglyMeasurable (cb_meas x)) ?_
    filter_upwards [ae_restrict_mem (cb_meas x)] with y hy
    exact hz (hu y hy)
  have he : (fun ψ => ∫ y in cb x, F y ψ) = fun ψ => ∫ y in cb x, G y ψ :=
    funext fun ψ => integral_congr_ae (eq ψ).symm
  rw [he]
  refine ⟨mul_nonneg hB (integral_nonneg fun y => zero_le_one.trans (env_one hC φ _)),
    hs.contDiff,fun j hj v hv => ?_⟩
  rw [hs.interchange hj, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hI.const_mul _) ?_
  filter_upwards [ae_restrict_mem (cb_meas x)] with y hy
  rw [show G y = F y from if_pos hy]
  exact (hp y hy φ h hh).bound j hj v hv

section Polynomials

lemma val_powers (T : TraceBound σ hσ {l}) (hC : 0 ≤ C)
    {y : E3} (hy : y ∈ cube l.pos) (φ : V) {t : ℝ} (ht : |t| ≤ 1) :
    let u := fun ψ : V => ((t * blockValue ψ y : ℝ) : ℂ)
    Jets q φ h n ((2^n)^3 * envelope C h φ y) (fun ψ => u ψ ^ 4) ∧
    Jets q φ h n (2^n * envelope C h φ y) (fun ψ => u ψ ^ 2) := by
  intro u
  have hv : Jets q φ h n (size h φ y) u := value_jets T hy φ (zeroIndex 2) ht
  have h₄ := size_four (h := h) hC φ y
  exact ⟨(pow_four hv).mono (mul_le_mul_of_nonneg_left h₄ (by positivity)),
    (pow_two hv).mono (mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ (size_one h φ y) (by decide : 2 ≤ 4)).trans h₄) (by positivity))⟩

def qcost (n L : ℕ) (K : ℝ) :=
  36 * sectionCost L K 2 * (((2:ℝ)^n)^3 + 6*K*2^n + 3*K^2) +
  48 * sectionCost L K 3 * (2^n + K) + 12 * sectionCost L K 4

lemma qcost_nn (h₁ : 0 < K₁) (n L : ℕ) : 0 ≤ qcost n L K₁ := by
  have := sectionCost_nonneg h₁ L 2
  have := sectionCost_nonneg h₁ L 3
  have := sectionCost_nonneg h₁ L 4
  unfold qcost
  positivity

def qbody (L : ℕ) (ε : ℝ) (D : Cov) (W : Finset Blk) (y : E3) (φ : V) :=
  let t : ℂ := blockValue φ y
  let b : ℂ := D.Cp 0
  36 * (covarianceSection L (scalingDimension ε) D 2 W y : ℂ) * (t^4 - 6*b*t^2 + 3*b^2) +
  48 * (covarianceSection L (scalingDimension ε) D 3 W y : ℂ) * (t^2 - b) +
  12 * (covarianceSection L (scalingDimension ε) D 4 W y : ℂ)

lemma qpoint (T : TraceBound σ hσ {l}) (hC : 0 ≤ C) (hl : 1 ≤ L)
    (he : ε ∈ Set.Ioc (0:ℝ) 1) (h₁ : 0 < K₁) (M : FluctuationLaw D) (W : Finset Blk)
    {y : E3} (hy : y ∈ cube l.pos) (φ : V) :
    Jets q φ h n (qcost n L K₁ * envelope C h φ y) (qbody L ε D.cov W y) := by
  let b : ℂ := D.cov.Cp 0
  let w := envelope C h φ y
  have hw : 1 ≤ w := env_one hC φ y
  have hb : ‖b‖ ≤ K₁ := by
    dsimp [b]
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (local_variances hl he D le_rfl).2.2
  have hc (a : ℝ) (ha : 0 ≤ a) (j : ℕ) :
      ‖(a:ℂ) * (covarianceSection L (scalingDimension ε) D.cov j W y : ℂ)‖ ≤
        a * sectionCost L K₁ j := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (section_bound hl he.1 h₁ M j W y) ha
  have h6 : ‖6*b‖ ≤ 6*K₁ := by rw [norm_mul]; norm_num; linarith
  have h3 : ‖3*b^2‖ ≤ 3*K₁^2*w := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hw)
    rw [norm_mul,norm_pow]
    norm_num
    gcongr
  have h36 : ‖36 * (covarianceSection L (scalingDimension ε) D.cov 2 W y : ℂ)‖ ≤
      36 * sectionCost L K₁ 2 := by simpa using hc 36 (by norm_num) 2
  have h48 : ‖48 * (covarianceSection L (scalingDimension ε) D.cov 3 W y : ℂ)‖ ≤
      48 * sectionCost L K₁ 3 := by simpa using hc 48 (by norm_num) 3
  have h12 : ‖12 * (covarianceSection L (scalingDimension ε) D.cov 4 W y : ℂ)‖ ≤
      12 * sectionCost L K₁ 4 * w := by
    simpa using (hc 12 (by norm_num) 4).trans
      (le_mul_of_one_le_right (mul_nonneg (by norm_num) (sectionCost_nonneg h₁ L 4)) hw)
  have hv := val_powers (n := n) (h := h) T hC hy φ (t := 1) (by simp)
  simp only [one_mul] at hv
  have h₄ := times ((hv.1.sub (times hv.2 h6)).add (Jets.const _ h3)) h36
  have h₂ := times (hv.2.sub (Jets.const b (hb.trans (le_mul_of_one_le_right h₁.le hw)))) h48
  refine ((h₄.add h₂).add (Jets.const _ h12)).mono ?_
  unfold w qcost
  exact le_of_eq (by ring)

theorem q_jets (T : TraceBound σ hσ {l}) (hC : 0 ≤ C) (hl : 1 ≤ L)
    (he : ε ∈ Set.Ioc (0:ℝ) 1) (h₁ : 0 < K₁) (M : FluctuationLaw D) (W : Finset Blk)
    (hh : 0 < h) {gL : ℂ} (hg : ‖gL‖ ≤ 3*d) (φ : V) :
    Jets q φ h n (9 * qcost n L K₁ * d^2 * budget C h φ)
      (extractQ L (scalingDimension ε) D.cov gL W) := by
  have hm (ψ : V) : AEStronglyMeasurable (fun y => qbody L ε D.cov W y ψ)
      (volume.restrict (cb l)) := by
    have ht : AEStronglyMeasurable (fun y => (blockValue ψ y : ℂ)) (volume.restrict (cb l)) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        (((PEstimate.value_cont ψ).mono cb_sub_cube).aestronglyMeasurable (cb_meas l))
    have hc (j : ℕ) : AEStronglyMeasurable
        (fun y => (covarianceSection L (scalingDimension ε) D.cov j W y : ℂ))
        (volume.restrict (cb l)) := Complex.continuous_ofReal.comp_aestronglyMeasurable
      (covarianceSection_measurable D j W).aestronglyMeasurable
    unfold qbody
    dsimp only
    fun_prop
  have hq := integral_jets (n := n) (x := l) T hC (qcost_nn h₁ n L) id continuous_id
    (fun _ hy => cb_sub_cube hy) (qbody L ε D.cov W) hm
    (fun _ hy ψ _ _ => qpoint T hC hl he h₁ M W (cb_sub_cube hy) ψ) hh φ
  simp only [id_eq,env_total] at hq
  have hg' : ‖gL ^ 2‖ ≤ (3*d)^2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hg 2
  exact (times hq hg').mono (le_of_eq (by ring))

def rbody (L : ℕ) (ε : ℝ) (a : Fin 6 → ℂ) (y : E3) (φ : V) :=
  extractionPolynomial a
    ((L:ℝ)^(-scalingDimension ε) * blockValue φ ((L:ℝ)⁻¹ • y))
    (fun ν => (L:ℝ)^(-scalingDimension ε - 1) * blockPartial φ ν ((L:ℝ)⁻¹ • y))

def rfactor (n : ℕ) := ((2:ℝ)^n)^3 + 2^n + 3*2^n + 1

lemma rpoint (T : TraceBound σ hσ {l}) (hC : 0 ≤ C) (hS : Sob σ hσ C)
    (hl : 1 ≤ L) (he : ε ∈ Set.Ioc (0:ℝ) 1) {a : Fin 6 → ℂ}
    (ha : ∀ i, ‖a i‖ ≤ B) {y : E3} (hy : (L : ℝ)⁻¹ • y ∈ cube l.pos) (φ : V) :
    Jets q φ h n (rfactor n * B * envelope C h φ ((L:ℝ)⁻¹ • y)) (rbody L ε a y) := by
  let z := (L:ℝ)⁻¹ • y
  let t := (L:ℝ)^(-scalingDimension ε)
  let t' := (L:ℝ)^(-scalingDimension ε - 1)
  have hscale (s : ℝ) (hs : s ≤ 0) : |(L:ℝ)^s| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hl) hs
  have ht : |t| ≤ 1 := hscale _ (by unfold scalingDimension; linarith [he.2])
  have ht' : |t'| ≤ 1 := hscale _ (by unfold scalingDimension; linarith [he.2])
  let u := fun ψ : V => ((t * blockValue ψ z : ℝ) : ℂ)
  let v := fun j (ψ : V) => ((t' * blockPartial ψ j z : ℝ) : ℂ)
  have hv : Jets q φ h n (size h φ z) u := value_jets T hy φ (zeroIndex 2) ht
  have hmix (j : Fin 3) :
      Jets q φ h n (B * (2^n * envelope C h φ z))
        (fun ψ => a (j.castAdd 3 + 2) * u ψ * v j ψ) := by
    have hw : Jets q φ h n (max 1 (max h |blockPartial φ j z|)) (v j) :=
      value_jets T hy φ ⟨Pi.single j 1,mem_mi.mpr (by fin_cases j <;> simp)⟩ ht'
    simp only [mul_assoc]
    exact times ((mul hv hw).mono (mul_le_mul_of_nonneg_left (size_mix hC hS φ j hy)
      (by positivity))) (ha _)
  have hm := sum_jets univ (F := fun j ψ => a (j.castAdd 3 + 2) * u ψ * v j ψ) (fun j _ => hmix j)
  have hp := val_powers (h := h) (n := n) T hC hy φ ht
  have h₅ := (ha 5).trans (le_mul_of_one_le_right ((norm_nonneg _).trans (ha 5))
    (env_one (h := h) hC φ z))
  refine ((((times hp.1 (ha 0)).add (times hp.2 (ha 1))).add hm).add (Jets.const _ h₅)).mono ?_
  simp only [z, card_univ, Fintype.card_fin, Nat.cast_ofNat, rfactor]
  exact le_of_eq (by ring)

def rcount (L : ℕ) := ((2 ^ (8 * (2 * L + 1) ^ 3) : ℕ) : ℝ)
def rcost (n L : ℕ) := rcount L * (8 * rfactor n * (L:ℝ)^3)

lemma rcount_nn (L) : 0 ≤ rcount L := Nat.cast_nonneg _
attribute [local irreducible] rcount

lemma rcost_nn (n L : ℕ) : 0 ≤ rcost n L := by
  have := rcount_nn L
  unfold rcost rfactor
  positivity

theorem r_jets (T : TraceBound σ hσ {l}) (hC : 0 ≤ C) (hS : Sob σ hσ C)
    (ho : Odd L) (he : ε ∈ Set.Ioc (0:ℝ) 1) {a : Finset Blk → Fin 6 → ℂ} (hB : 0 ≤ B)
    (ha : ∀ X, IsPoly L 0 X → X.card ≤ 8 → ∀ i, ‖a X i‖ ≤ B)
    {W : Finset Blk} (hw : W.card ≤ 8) (hh : 0 < h) (φ : V) :
    Jets q φ h n (rcost n L * B * budget C h φ)
      (localExtractR L (scalingDimension ε) W a) := by
  let G := fun X (x : Blk) (ψ : V) => ∫ y in cb x, rbody L ε (a X) y ψ
  let F := fun X (ψ : V) => ∑ x ∈ X.filter (fun x => up (L := L) x = l), G X x ψ
  let b := rfactor n * B * ((L:ℝ)^3 * budget C h φ)
  have h₀ : 0 ≤ rfactor n * B := by unfold rfactor; positivity
  have hb : 0 ≤ b := mul_nonneg h₀ (mul_nonneg (by positivity) (budget_pos hC φ).le)
  have hF (X) (hX : X ∈ FSp.clos L W) : Jets q φ h n (8*b) (F X) := by
    obtain ⟨hp,h8,_⟩ := (mem_filter.mp hX).2
    refine (sum_jets (X.filter (fun x => up (L := L) x = l)) (A := b) (F := G X) ?_).mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (card_filter_le _ _).trans h8) hb)
    intro x hx
    have hx' := (mem_filter.mp hx).2
    have hu (y) (hy : y ∈ cb x) : (L:ℝ)⁻¹ • y ∈ cube l.pos := by
      rw [← hx']
      exact cb_sub_cube (shrink_cb ho x ⟨y,hy,rfl⟩)
    have hm (ψ : V) : AEStronglyMeasurable (fun y => rbody L ε (a X) y ψ)
        (volume.restrict (cb x)) := by
      have hc (i : {a // a ∈ mi 2}) : ContinuousOn
          (fun y => fieldTrace ψ ⟨l,mem_singleton_self l⟩ i ((L:ℝ)⁻¹ • y)) (cb x) :=
        ((fieldHasTraces ψ).1 _ _).1.comp (continuous_const_smul _).continuousOn hu
      have hv : ContinuousOn (fun y => blockValue ψ ((L:ℝ)⁻¹ • y)) (cb x) := hc _
      have hj (i) : ContinuousOn (fun y => blockPartial ψ i ((L:ℝ)⁻¹ • y)) (cb x) :=
        hc ⟨Pi.single i 1,mem_mi.mpr (by fin_cases i <;> simp)⟩
      apply ContinuousOn.aestronglyMeasurable _ (cb_meas x)
      unfold rbody extractionPolynomial
      fun_prop
    exact (integral_jets T hC h₀ _ (continuous_const_smul _) hu (rbody L ε (a X)) hm
      (fun _ hy ψ _ _ => rpoint T hC hS ho.pos he (ha X hp h8) (hu _ hy) ψ) hh φ).mono
        (mul_le_mul_of_nonneg_left (env_shrink ho hx' hC φ) h₀)
  refine (sum_jets _ hF).mono ?_
  have ht : ((FSp.clos L W).card : ℝ) ≤ rcount L := by
    unfold rcount
    exact Nat.cast_le.mpr (card_clos_le (L := L) hw)
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 8*b)).trans_eq ?_
  unfold b rcost
  ring

end Polynomials

section Perturbation

/-- 抽取总函数在复参数上的延拓，含真空项。 -/
def perturbed (L : ℕ) (ε : ℝ) (D : Cov) (gL : ℂ) (a : Finset Blk → Fin 6 → ℂ)
    (z : ℂ) (W : Finset Blk) (φ : V) :=
  z^2 * extractQ L (scalingDimension ε) D gL W φ +
  z^3 * localExtractR L (scalingDimension ε) W a φ

def price (n L : ℕ) (K J : ℝ) := 1 + 9 * qcost n L K + rcost n L * J

lemma price_pos (h₁ : 0 < K₁) (hA : 0 < A) (n L : ℕ) : 0 < price n L K₁ A := by
  have := qcost_nn h₁ n L
  have := rcost_nn n L
  unfold price
  positivity

def amount (d η : ℝ) (z : ℂ) := ‖z‖^2 * d^2 + ‖z‖^3 * d^(11/4-η)

lemma amount_nn (hd : 0 < d) (η : ℝ) (z : ℂ) : 0 ≤ amount d η z := by
  unfold amount
  positivity

theorem perturbed_jets (T : TraceBound σ hσ {l}) (hC : 0 ≤ C) (hS : Sob σ hσ C)
    (ho : Odd L) (he : ε ∈ Set.Ioc (0:ℝ) 1) (h₁ : 0 < K₁) (M : FluctuationLaw D)
    (hA : 0 < A) (hd : 0 < d) {gL : ℂ} (hg : ‖gL‖ ≤ 3*d)
    {a : Finset Blk → Fin 6 → ℂ}
    (ha : ∀ X, IsPoly L 0 X → X.card ≤ 8 → ∀ i, ‖a X i‖ ≤ A*d^(11/4-η))
    (z : ℂ) {W : Finset Blk} (hw : W.card ≤ 8) (hh : 0 < h) (φ : V) :
    Jets q φ h n (price n L K₁ A * amount d η z * budget C h φ)
      (perturbed L ε D.cov gL a z W) := by
  have hq := times (q_jets (n := n) T hC ho.pos he h₁ M W hh hg φ) (norm_pow z 2).le
  have hr := times (r_jets (n := n) T hC hS ho he (by positivity) ha hw hh φ) (norm_pow z 3).le
  refine (hq.add hr).mono ?_
  have h₁' := qcost_nn h₁ n L
  have h₂' := rcost_nn n L
  have h₃ := budget_pos (h := h) hC φ
  have hq' : 9 * qcost n L K₁ ≤ price n L K₁ A := by unfold price; linarith [mul_nonneg h₂' hA.le]
  have hr' : rcost n L * A ≤ price n L K₁ A := by unfold price; linarith
  calc
    _ = (9 * qcost n L K₁ * (‖z‖^2 * d^2) + rcost n L * A * (‖z‖^3 * d^(11/4-η))) *
        budget C h φ := by ring
    _ ≤ _ := by unfold amount; rw [mul_add (price ..)]; gcongr

end Perturbation

section Exponential

def cap (n : ℕ) (K : ℝ) := (PotentialEstimate.scale n (max 1 K))⁻¹

lemma cap_bounds (n : ℕ) (K : ℝ) : 0 < cap n K ∧ cap n K ≤ 1 := by
  have h := PotentialEstimate.scale_one n (le_max_left 1 K)
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le h), inv_le_one_of_one_le₀ h⟩

def factor (n L : ℕ) (K A : ℝ) :=
  (1 + n * (2:ℝ)^n) * (Readout.count * (2 * price n L K A))

def margin (n L : ℕ) (K A C κ : ℝ) :=
  min (1 / (4 * (2 + (L:ℝ)^4))) (κ / (1 + C)) / (1 + factor n L K A)

lemma factor_nn (h₁ : 0 < K₁) (hA : 0 < A) (n L : ℕ) : 0 ≤ factor n L K₁ A := by
  have := count_nonneg
  have := price_pos h₁ hA n L
  unfold factor
  positivity

lemma margin_pos (h₁ : 0 < K₁) (hA : 0 < A) (hC : 0 ≤ C) (hk : 0 < κ) (n L : ℕ) :
    0 < margin n L K₁ A C κ := by
  have := factor_nn h₁ hA n L
  unfold margin
  positivity

lemma absorb (h₁ : 0 < K₁) (hA : 0 < A) (hC : 0 ≤ C) (hk : 0 < κ)
    (hd : d ∈ Set.Ioc (0:ℝ) 1) (hh : 0 < h) (hr : d*h^4 ≤ 1) (φ : V)
    {u : ℝ}
    (hs : u ≤ margin n L K₁ A C κ * d ∨
      (u ≤ margin n L K₁ A C κ ∧ φ = 0 ∧ h ≤ L)) :
    factor n L K₁ A * u * budget C h φ ≤
      Real.log 2 + d / 4 * quarticOn Set.univ φ + κ * gradientEnergy φ := by
  let f := factor n L K₁ A
  let m := margin n L K₁ A C κ
  let a := 2 + (L:ℝ)^4
  have ha : 2 ≤ a := le_add_of_nonneg_right (by positivity)
  have hap : 0 < a := by linarith
  have hf : 0 ≤ f := factor_nn h₁ hA _ _
  have hm : 0 < m := margin_pos h₁ hA hC hk _ _
  have hm' : f*m ≤ min (1/(4*a)) (κ/(1+C)) := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hm.le).trans_eq ?_
    change (1+f) * (_ / (1+f)) = _
    rw [mul_div_cancel₀ _ (by positivity)]
  have hma : f*m*a ≤ 1/4 := by
    have h' := (le_div_iff₀ (by positivity)).mp (le_min_iff.mp hm').1
    linarith only [h']
  have hmc : f*m*C ≤ κ := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (mul_nonneg hf hm.le)).trans ?_
    exact (le_div_iff₀ (by positivity)).mp (le_min_iff.mp hm').2
  have hmq : f*m ≤ 1/4 := by nlinarith only [ha,hma,mul_nonneg hf hm.le]
  have hQ := PotentialEstimate.quartic_nonneg Set.univ φ
  have hG := gradient_nn φ
  have hdp := hd.1
  have hb := budget_pos (h := h) hC φ
  have hlog : (1:ℝ)/4 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  change f * u * budget C h φ ≤ _
  rcases hs with hs|⟨hs,rfl,ht⟩
  · have hscale : d * budget C h φ ≤ a + C * gradientEnergy φ + d * quarticOn Set.univ φ := by
      unfold budget
      linarith only [hr,hd.2,ha,mul_le_of_le_one_left (mul_nonneg hC hG) hd.2]
    calc
      _ ≤ f * (m*d) * budget C h φ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hf) hb.le
      _ = f*m * (d * budget C h φ) := by ring
      _ ≤ f*m * (a + C * gradientEnergy φ + d * quarticOn Set.univ φ) :=
        mul_le_mul_of_nonneg_left hscale (mul_nonneg hf hm.le)
      _ ≤ _ := by
        linarith only [hma,hlog,mul_le_mul_of_nonneg_right hmc hG,
          mul_le_mul_of_nonneg_right hmq (mul_nonneg hdp.le hQ)]
  · have hb' : budget C h (0 : V) ≤ a := by
      rw [budget_zero]
      unfold a
      linarith [pow_le_pow_left₀ hh.le ht 4]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hs hf) hb' hb.le (mul_nonneg hf hm.le)).trans
      ((hma.trans hlog).trans ?_)
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ d / 4 * quarticOn Set.univ (0 : V))).trans
      (le_add_of_nonneg_right (by positivity))

variable {g m : ℂ}

/-- 单块势保留四次衰减；本引理不限制扰动系数的来源。 -/
theorem exp_perturbation (T : TraceBound σ hσ {l})
    (hr : d/2 ≤ g.re) (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d) {b : ℝ} (hb : |b| ≤ K₁)
    (hd : 0 < d) (hd' : d ≤ cap n K₁ ^ 4) (hh : 0 < h) (hh' : d*h^4 ≤ cap n K₁ ^ 4)
    (φ : V) {f : Field σ hσ {l} → ℂ} (hf : Jets q φ h n A f)
    (hsmall : (1 + n * (2:ℝ)^n) * A ≤
      Real.log 2 + d/4 * quarticOn Set.univ φ + κ * gradientEnergy φ) :
    fieldJet n h (fun ψ => Complex.exp (-potential Set.univ g m b ψ + f ψ)) φ ≤
      ENNReal.ofReal (4 * largeReg κ φ) := by
  have hv := PotentialEstimate.stable_radius n (le_max_left 1 K₁) T MeasurableSet.univ
    hd hd' hr hg hm (hb.trans (le_max_right _ _)) hh hh' φ
  have he := exp_bound hh.le hf
  simp_rw [Complex.exp_add]
  refine (QEstimate.jet_mul hh.le (QEstimate.exp_smooth n T g m b) hf.smooth.cexp φ).trans
    ((mul_le_mul hv he zero_le zero_le).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hcard : positiveBlocks {l} Set.univ ≤ 1 :=
    (card_filter_le _ _).trans_eq (card_singleton _)
  rw [mul_assoc, ← Real.exp_add]
  calc
    _ ≤ (2:ℝ)^1 * Real.exp (Real.log 2 + κ * gradientEnergy φ) := by
      exact mul_le_mul (pow_le_pow_right₀ one_le_two hcard)
        (Real.exp_le_exp.mpr (by linarith only [hsmall])) (Real.exp_pos _).le (by norm_num)
    _ = _ := by rw [Real.exp_add, Real.exp_log zero_lt_two, largeReg]; ring

/-- 对一般复参数 `z` 的抽取指数给出全场和零场共用的逐点稳定性界。
全场条件为 `R * amount ≤ margin * d`，零场可用 `R * amount ≤ margin`。 -/
theorem perturbed_exponential_stable (T : TraceBound σ hσ {l}) (hC : 0 ≤ C)
    (hS : Sob σ hσ C) (ho : Odd L) (he : ε ∈ Set.Ioc (0:ℝ) 1) (h₁ : 0 < K₁)
    (M : FluctuationLaw D) (hA : 0 < A) (hk : 0 < κ) (hd : d ∈ Set.Ioc (0:ℝ) 1)
    (hd' : d ≤ cap n K₁ ^ 4) (hh : 0 < h) (hh' : d*h^4 ≤ cap n K₁ ^ 4)
    (hr : d/2 ≤ g.re) (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d)
    {a : Finset Blk → Fin 6 → ℂ}
    (ha : ∀ X, IsPoly L 0 X → X.card ≤ 8 → ∀ i, ‖a X i‖ ≤ A*d^(11/4-η))
    {R : ℝ} (hR : 0 ≤ R) (z : ℂ) (w : Finset Blk → ℂ)
    (hw : ∀ W ∈ sm L l, ‖w W‖ ≤ 2*R) (φ : V)
    (hs : R * amount d η z ≤ margin n L K₁ A C κ * d ∨
      (R * amount d η z ≤ margin n L K₁ A C κ ∧ φ = 0 ∧ h ≤ L)) :
    fieldJet n h (fun ψ => Complex.exp (-potential Set.univ g m (D.cov.Cp 0) ψ -
      ∑ W ∈ sm L l, w W * perturbed L ε D.cov g a z W ψ)) φ ≤
        ENNReal.ofReal (4 * largeReg κ φ) := by
  have hp := price_pos h₁ hA n L
  have hz := amount_nn hd.1 η z
  have hb := budget_pos (h := h) hC φ
  let F := fun W (ψ : V) => w W * perturbed L ε D.cov g a z W ψ
  have hsum := sum_jets (sm L l) (F := F) (fun W hW =>
    times (perturbed_jets (n := n) T hC hS ho he h₁ M hA hd.1 hg ha z
      ((mem_sm_iff ho.pos).mp hW).2.1 hh φ) (hw W hW))
  have hneg := times hsum (z := (-1:ℂ)) (by simp : ‖(-1:ℂ)‖ ≤ 1)
  simp only [one_mul,neg_one_mul] at hneg
  simp only [sub_eq_add_neg]
  refine exp_perturbation T hr hg hm (local_variances ho.pos he D le_rfl).2.2
    hd.1 hd' hh hh' φ hneg ?_
  have hd4 := hh'.trans (pow_le_one₀ (cap_bounds n K₁).1.le (cap_bounds n K₁).2)
  refine le_trans ?_ (absorb h₁ hA hC hk hd hh hd4 φ hs)
  calc
    _ ≤ (1 + n * (2:ℝ)^n) * (Readout.count *
        (2*R * (price n L K₁ A * amount d η z * budget C h φ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sm_count ho.pos l)
        (by positivity)) (by positivity)
    _ = _ := by unfold factor; ring

end Exponential

section Actual

/-- 同一读出常数控制全部六个系数，包括三个混合项。 -/
theorem all_coefficients (hn : 9 ≤ n) (hl : 1 ≤ L) (he : ε ∈ Set.Ioc (0:ℝ) 1)
    (h₁ : 0 < K₁) (h₀ : 0 < K₀) (ha : 0 < A) (hc : 0 < c)
    (hd : d ∈ Set.Ioc (0:ℝ) 1) (hr : d * (referenceRadius L ε)^4 ≤ 1)
    (hm : (referenceRadius L ε / activityRadius c d)^n ≤ d^2)
    (H : LocalEstimates n K₁ K₀ Kᵥ Cₗ A κ κ' c (1/8) γK σ L hσ ε d p D M)
    {u : StepInput σ hσ} (hu : InStepRange n L A A κ c ε d δ η u) (hμ : ‖u.m‖ ≤ d) :
    ∀ X, IsPoly L 0 X → X.card ≤ 8 → ∀ i,
      ‖stepRCoef L ε D.cov M.P u X i‖ ≤ allowance K₁ K₀ A * d^(11/4-η) := by
  intro X hx h8
  let a := stepRCoef L ε D.cov M.P u X
  let t := referenceRadius L ε
  let U := allowance K₁ K₀ A * d^(11/4-η)
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have ht : 1 ≤ t := Real.one_le_rpow hL (by linarith [he.1])
  have hle : allowance K₁ K₀ A * (L:ℝ)^(-5:ℝ) * d^(11/4-η) ≤ U :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (allowance_pos h₁ h₀ ha).le
      (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num))) (Real.rpow_nonneg hd.1.le _)
  obtain ⟨h₄,h₂,h₅,hmix⟩ := per_polymer hn hl he h₁ h₀ ha hc hd hr hm H hu hμ hx h8
  have h2 (j : Fin 3) : ‖a (j.castAdd 3 + 2)‖ ≤ U :=
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ ht)).trans ((hmix j).trans hle)
  intro i
  fin_cases i
  · exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ ht)).trans (h₄.trans hle)
  · exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ ht)).trans (h₂.trans hle)
  · exact h2 0
  · exact h2 1
  · exact h2 2
  · exact h₅.trans hle

lemma step_eq (u : StepInput σ hσ) (L : ℕ) (ε : ℝ) (D : Cov) (P : Measure Sm)
    (W : Finset Blk) (l : Blk) (ψ : Field σ hσ {l}) :
    stepF₀ L ε D P u W l + stepF₁ L ε D P u W l ψ =
      perturbed L ε D (((L:ℝ)^ε : ℝ) * u.g) (stepRCoef L ε D P u) 1 W ψ := by
  simp only [stepF₀,stepF₁,extractF₁,perturbed,one_pow,one_mul]
  ring

lemma eta_power (hd : d ∈ Set.Ioc (0:ℝ) 1) (hη : η ∈ Set.Icc (0:ℝ) (3/16)) :
    d^(11/4-η) ≤ d^2 :=
  (Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 (by linarith [hη.2] : (2:ℝ) ≤ 11/4-η)).trans_eq
    (Real.rpow_two _)

lemma radii {cₗ R m : ℝ} (hc : 0 < cₗ) (hm : cₗ ≤ m/2) (hR : 2 < R)
    (hd : d ∈ Set.Ioc (0:ℝ) 1) (hδ : d ≤ cₗ / R) (hη : η ∈ Set.Icc (0:ℝ) (3/16)) :
    R ≤ cₗ*d⁻¹ ∧ R ≤ cₗ*(d^2)⁻¹ ∧
    cₗ*d⁻¹ * amount d η 1 ≤ m*d ∧ cₗ*(d^2)⁻¹ * amount d η 1 ≤ m := by
  have hp := hd.1
  have hp' : 0 < R := by linarith
  have hr : R ≤ cₗ*d⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
    exact (le_div_iff₀ hp').mp hδ
  have h2 : d^2 ≤ d := by rw [sq]; exact mul_le_of_le_one_right hp.le hd.2
  have hamt : amount d η 1 ≤ 2*d^2 := by
    simp only [amount,norm_one,one_pow,one_mul,two_mul]
    exact add_le_add le_rfl (eta_power hd hη)
  refine ⟨hr,hr.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2) hc.le),?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left hamt (by positivity : 0 ≤ cₗ*d⁻¹)).trans ?_
    calc
      _ = (2*cₗ)*d := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hp.le
  · refine (mul_le_mul_of_nonneg_left hamt (by positivity : 0 ≤ cₗ*(d^2)⁻¹)).trans ?_
    rw [show cₗ*(d^2)⁻¹ * (2*d^2) = 2*cₗ by field_simp]
    linarith

lemma vacuum_small (ho : Odd L) (he : ε ∈ Set.Ioc (0:ℝ) 1) (h₁ : 0 < K₁)
    (M : FluctuationLaw D) (hd : d ∈ Set.Ioc (0:ℝ) 1) (u : StepInput σ hσ)
    (hg : ‖(((L:ℝ)^ε:ℝ) * u.g : ℂ)‖ ≤ 3*d) (hη : η ∈ Set.Icc (0:ℝ) (3/16))
    (hB : 0 < B) (hdv : d ≤ Real.log 2 / (vacuumPrice L K₁ B + 1))
    (hu : ∀ X, IsPoly L 0 X → X.card ≤ 8 → ∀ i,
      ‖stepRCoef L ε D.cov M.P u X i‖ ≤ B*d^(11/4-η))
    (l : Blk) (hl : l.lev = 1) :
    ‖∑ W ∈ sm L l, stepF₀ L ε D.cov M.P u W l‖ ≤ Real.log 2 := by
  have hcost := vacuumPrice_nonneg h₁ hB L
  have hp := hd.1
  have ha (X) (hx : IsPoly L 0 X) (h8 : X.card ≤ 8) (i) :=
    (hu X hx h8 i).trans (mul_le_mul_of_nonneg_left (eta_power hd hη) hB.le)
  refine (vacuum ho he h₁ M hd.1 u hg hB (fun X hx h8 =>
    ⟨ha X hx h8 0, ha X hx h8 1, ha X hx h8 5⟩) l hl).trans ?_
  have hv := (le_div_iff₀ (by positivity)).mp hdv
  rw [sq]
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp.le hd.2) hcost).trans ?_
  linarith only [hp,hv]

end Actual

end Stability

open Stability Readout

/-- B11 在真实一步抽取数据上的两个稳定性半径。 -/
theorem stability_uniform {n σ : ℕ} {K₁ A κ κ' : ℝ} (hn : 9 ≤ n) (hs : 4 ≤ σ)
    (h₁ : 0 < K₁) (ha : 0 < A) (hk : 0 < κ) (hk' : κ' ∈ Set.Ioc 0 κ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (cmin K₀ : ℝ), 0 < cmin → 0 < K₀ →
    ∀ (L : ℕ), Odd L → 180 ≤ L → ∃ b : ℝ, 0 < b ∧
    ∀ (cₗ extractRadius : ℝ), 0 < cₗ → cₗ ≤ b → 2 < extractRadius →
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ {Kᵥ Cₗ γK ε gbar c p η : ℝ} {hσ : 2 ≤ σ},
    c ∈ Set.Icc cmin c₀ → ε ∈ Set.Ioc (0:ℝ) (1/5) → (L:ℝ)^ε ≤ 2 →
    gbar ∈ Set.Ioc (0:ℝ) d₀ → η ∈ Set.Icc (0:ℝ) (3/16) →
    ∀ {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D},
    LocalEstimates n K₁ K₀ Kᵥ Cₗ A κ κ' c (1/8) γK σ L hσ ε gbar p D M →
    ∀ (δ : ℝ) (u : StepInput σ hσ), 0 ≤ δ → δ ≤ 1 / 6 →
    InStepRange n L A A κ c ε gbar δ η u →
    let h := activityRadius c gbar
    let hstar := referenceRadius L ε
    let R := cₗ * gbar⁻¹
    let Rstar := cₗ * (gbar ^ 2)⁻¹
    extractRadius ≤ R ∧ extractRadius ≤ Rstar ∧
    ExtractionStable L ε R D.cov u.g u.m (stepF₀ L ε D.cov M.P u)
      (stepF₁ L ε D.cov M.P u) (fun _ => fieldNorm n h κ) ∧
    ExtractionStable L ε Rstar D.cov u.g u.m (stepF₀ L ε D.cov M.P u)
      (stepF₁ L ε D.cov M.P u) (fun _ => zeroFieldNorm n hstar) := by
  obtain ⟨C,hC,hS⟩ := sob_exists hs
  obtain ⟨hc₀,hc₁⟩ := cap_bounds n K₁
  refine ⟨cap n K₁,hc₀,?_⟩
  intro cmin K₀ hmin h₀ L ho _
  let J := allowance K₁ K₀ A
  have hJ : 0 < J := allowance_pos h₁ h₀ ha
  have hb := margin_pos h₁ hJ hC.le (hk'.1.trans_le hk'.2) n L
  refine ⟨margin n L K₁ J C κ / 2, half_pos hb,?_⟩
  intro cₗ E hcₗ hcₗ' hE
  obtain ⟨s,hs₀,hread⟩ := readout_threshold n L cmin A
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast ho.pos
  have hLp := zero_lt_one.trans_le hL
  have hep : 0 < E := by linarith
  have hv := vacuumPrice_nonneg h₁ hJ L
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  let d₀ := min (min s (cap n K₁ ^ 4 / (L:ℝ)^4))
    (min (cₗ / E) (Real.log 2 / (vacuumPrice L K₁ J + 1)))
  refine ⟨d₀,by unfold d₀; positivity,?_⟩
  intro Kᵥ Cₗ γK ε d c p η hσ hc he hLe hd hη D M H δ u _ hδ hu h t R Rstar
  obtain ⟨hda,hdb⟩ := le_min_iff.mp hd.2
  obtain ⟨hds,hdc⟩ := le_min_iff.mp hda
  obtain ⟨hdr,hdv⟩ := le_min_iff.mp hdb
  obtain ⟨hd₁,hdL,hq,hm⟩ := hread d ⟨hd.1,hds⟩
  have hd' : d ∈ Set.Ioc (0:ℝ) 1 := ⟨hd.1,hd₁⟩
  have hdp := hd.1
  have he' : ε ∈ Set.Ioc (0:ℝ) 1 := ⟨he.1,by linarith [he.2]⟩
  have hcp := hmin.trans_le hc.1
  have hh : 0 < h := by unfold h activityRadius; positivity
  obtain ⟨ht,ht'⟩ := reference_bounds ho.pos he'
  have hd4 := (le_div_iff₀ (by positivity)).mp hdc
  have hd₀ := (le_mul_of_one_le_right hdp.le (one_le_pow₀ hL)).trans hd4
  have htt := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le ht' 4) hdp.le
  have hhh : d*h^4 ≤ cap n K₁ ^ 4 := by
    rw [show d*h^4 = c^4 from radius_fourth hdp c]
    exact pow_le_pow_left₀ hcp.le hc.2 _
  obtain ⟨_,_,hμ,hr,hg,hM⟩ := local_couplings ho.pos he' hLe hdp hm
    (coupling_widen ha hd' hδ hu.couplings)
  have hratio := ratio hn ho.pos he' hmin hc.1 hd' hq
  have hcoef := all_coefficients hn ho.pos he' h₁ h₀ ha hcp hd' (htt.trans hdL) hratio H hu hμ
  have hzero := vacuum_small ho he' h₁ M hd' u hg hη hJ hdv hcoef
  obtain ⟨hR,hR',hfull,hstar⟩ := radii hcₗ hcₗ' hE hd' hdr hη
  refine ⟨hR,hR',fun l hl => ⟨hzero l hl,?_⟩,fun l hl => ⟨hzero l hl,?_⟩⟩
  · intro w hw
    refine iSup_le fun φ => (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr
      (show 0 < largeReg κ φ from Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).mpr ?_
    have hst := perturbed_exponential_stable (trace_bound_uniform hs) hC.le hS ho he' h₁ M
      hJ hk hd' hd₀ hh hhh hr hg hM hcoef (hep.le.trans hR) 1 w hw φ (Or.inl hfull)
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ENNReal.ofReal_ofNat] at hst
    simp_rw [step_eq]
    exact hst
  · intro w hw
    have hst := perturbed_exponential_stable (l := l) (trace_bound_uniform hs) hC.le hS ho he' h₁ M
      hJ hk hd' hd₀ ht (htt.trans hd4) hr hg hM hcoef (hep.le.trans hR') 1 w hw 0
      (Or.inr ⟨hstar,rfl,ht'⟩)
    simp_rw [step_eq]
    rw [show largeReg κ (0 : Field σ hσ {l}) = 1 by simp [largeReg,gradientEnergy],
      mul_one, ENNReal.ofReal_ofNat] at hst
    exact hst

end
end ConformalPhi4.BMS.Order
