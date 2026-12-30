import ConformalPhi4.UV.Boxes
import ConformalPhi4.Limit.ScaleFamily

/-! §8。把几何尺度上的比较传到任意正实序列。最后一个不足一层的
伸缩只作用在检验函数上，先利用参考律的 DScale 再取极限。 -/
open MeasureTheory Filter Topology Set
open scoped SchwartzMap ENNReal
namespace ConformalPhi4.Flow.FC.UV
open BMS
open Abstract (scale scale_apply)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

variable {Δ t L : ℝ} {μ ν : Law}

def expand (Δ t : ℝ) (φ : Field R3) : Field R3 :=
  (φ : 𝓢(R3,ℝ) →L[ℝ] ℝ).comp (scale Δ t)

theorem expand_continuous (Δ t : ℝ) : Continuous (expand Δ t) :=
  WeakDual.continuous_of_continuous_eval fun x => FieldBorel.cont_ev (scale Δ t x)

theorem expand_char (Δ t : ℝ) (μ : Law) (f : 𝓢(R3,ℝ)) :
    char (μ.map (expand Δ t)) f = char μ (scale Δ t f) :=
  integral_map (expand_continuous Δ t).measurable.aemeasurable
    (WeakConv.cexp_cont f).aestronglyMeasurable

theorem invariant_char (h : DScale Δ ν) (t : ℝ) (f : 𝓢(R3,ℝ)) :
    char ν (scale Δ t f) = char ν f := by
  let u (f : 𝓢(R3,ℝ)) := fun φ : Field R3 => fun _ : Fin 1 => φ f
  have hm (f : 𝓢(R3,ℝ)) : Measurable (u f) :=
    measurable_pi_lambda _ fun _ => (FieldBorel.cont_ev f).measurable
  have eq : ν.map (u (scale Δ t f)) = ν.map (u f) :=
    h _ (Real.exp_pos t) 1 (fun _ => f) (fun _ => scale Δ t f) (fun _ => scale_apply Δ t f)
  let G := fun z : Fin 1 → ℝ => Complex.exp ((z 0:ℂ) * Complex.I)
  have hg : Continuous G := by unfold G; fun_prop
  have e (p : 𝓢(R3,ℝ)) : char ν p = ∫ z, G z ∂(ν.map (u p)) :=
    (integral_map (hm p).aemeasurable hg.aestronglyMeasurable).symm
  rw [e,e f,eq]

theorem fU_scale {r : ℝ} (hr : 0 < r) (t Δ : ℝ) (p : 𝓢(R3,ℝ)) :
    fU Δ r (scale Δ t p) = fU Δ (r / Real.exp t) p := by
  funext x
  rw [fU,fU,scale_apply,smul_smul,Real.div_rpow hr.le (Real.exp_pos _).le,
    show Δ-3 = -(3-Δ) by ring,Real.rpow_neg (Real.exp_pos _).le,
    show (Real.exp t)⁻¹ * r = r / Real.exp t by rw [inv_mul_eq_div],
    div_eq_mul_inv (r ^ (3-Δ))]
  rw [mul_assoc]

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {B : Thresholds P} {w : Weights} {a b : ℝ} {ha : 0 < a} {hb : 0 < b}

/-- 同一临界轨道上，两个定理 F 极限是彼此的推前。 -/
theorem IR.rescale (H : Ready B w e) (O : Orbit P e)
    (hu : IR (scalingDimension e) ρ O.g O.m ha μ)
    (hv : IR (scalingDimension e) ρ O.g O.m hb ν) (ht : a / Real.exp t = b) :
    μ.map (expand (scalingDimension e) t) = ν := by
  have := hu.1
  have := hv.1
  have hm := Measure.isProbabilityMeasure_map (μ := μ)
    (expand_continuous (scalingDimension e) t).measurable.aemeasurable
  apply Determined.ext_charFun_cs
  intro f hf
  change char _ _ = char _ _
  rw [expand_char]
  have hl := hu.box_limit H O (Limit.scale_cs (scalingDimension e) t hf)
  rw [fU_scale (mul_pos ha N.length),mul_div_right_comm,ht] at hl
  exact tendsto_nhds_unique hl (hv.box_limit H O hf)

theorem split_scale (hL : 1 < L) {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : x ≤ (L^k)⁻¹) :
    ∃ n ≥ k, ∃ t ∈ Icc 0 (Real.log L), (L^n)⁻¹ / Real.exp t = x := by
  have hl := zero_lt_one.trans hL
  have hk' : L^k ≤ x⁻¹ := by
    simpa using (one_div_le_one_div_of_le hx hk)
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near ((one_le_pow₀ hL.le).trans hk') hL
  have hn : k ≤ n := by
    have := (pow_lt_pow_iff_right₀ hL).mp (hk'.trans_lt h₂)
    omega
  have hp := pow_pos hl n
  have hh : 1 ≤ x⁻¹ / L^n := (one_le_div hp).mpr h₁
  have hq : x⁻¹ / L^n ≤ L := (div_le_iff₀ hp).mpr (by rw [← pow_succ']; exact h₂.le)
  refine ⟨n,hn,_,⟨Real.log_nonneg hh,Real.log_le_log (zero_lt_one.trans_le hh) hq⟩,?_⟩
  rw [Real.exp_log (zero_lt_one.trans_le hh)]
  field_simp

/-- 比较的量词是先控制放大倍数，再送内部胞腔积分深度到无穷。
深度的下界可以依赖 n 和检验函数。 -/
def GridComparison (H : Ready B w e) (O : Orbit P e) (ν : Law) : Prop :=
  ∀ S, Limit.Tests S → ∀ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ f ∈ S,
    ∀ᶠ j : ℕ in atTop, dist
      (finiteChar (H.volumeData O) (fU (scalingDimension e) ((P.L:ℝ)^n)⁻¹ f) j)
      (char ν f) ≤ δ

theorem GridComparison.char_limit {H : Ready B w e} {O : Orbit P e}
    (h : GridComparison H O ν) (hi : DScale (scalingDimension e) ν)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ht : Tendsto a atTop (𝓝 0))
    {π : ℕ → Law} (hp : ∀ n, IR (scalingDimension e) ρ O.g O.m (ha n) (π n))
    {f : 𝓢(R3,ℝ)} (hf : HasCompactSupport f) :
    Tendsto (fun i => char (π i) f) atTop (𝓝 (char ν f)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    (h _ (Limit.scale_tests (scalingDimension e) hf
      (isCompact_Icc (a := 0) (b := Real.log P.L))) _ (half_pos hδ))
  have hlim := ht.mul_const N.ℓ
  rw [zero_mul] at hlim
  have hx : 0 < ((P.L:ℝ)^k)⁻¹ := inv_pos.mpr (pow_pos (zero_lt_one.trans P.L1) _)
  filter_upwards [hlim.eventually_le_const hx] with i hi'
  obtain ⟨n,hn,t,ht',he⟩ := split_scale P.L1 (mul_pos (ha i) N.length) hi'
  have h₁ := hk n hn _ (mem_image_of_mem _ ht')
  rw [fU_scale (inv_pos.mpr (pow_pos (zero_lt_one.trans P.L1) n)),he,
    invariant_char hi] at h₁
  exact (le_of_tendsto (((hp i).box_limit H O hf).dist tendsto_const_nhds) h₁).trans_lt
    (half_lt_self hδ)

def Tight (O : Orbit P e) : Prop :=
  ∀ δ : ℝ≥0∞, 0 < δ → ∃ m k : ℕ, ∀ (a : ℝ) (ha : 0 < a), a ≤ 1 →
    ∀ π, IR (scalingDimension e) ρ O.g O.m ha π →
      π (FieldBorel.KK R3 m k)ᶜ ≤ δ

theorem GridComparison.atCoupling {H : Ready B w e} {O : Orbit P e}
    (h : GridComparison H O ν) (hi : DScale (scalingDimension e) ν)
    (hν : IsProbabilityMeasure ν) (htight : Tight O) :
    AtCoupling (scalingDimension e) ρ O.g O.m ν := by
  refine ⟨fun _ ha => weak_limit_of_theoremFData (H.hasData O ha),hν,?_⟩
  intro a ha ht π hp
  have pp (n) := (hp n).1
  obtain ⟨k,hk⟩ := eventually_atTop.mp (ht.eventually_le_const one_pos)
  let u := fun n => π (n+k)
  have pu (n) : IsProbabilityMeasure (u n) := pp _
  have tight (δ : ℝ≥0∞) (hd : 0 < δ) :
      ∃ m N : ℕ, ∀ n, u n (FieldBorel.KK R3 m N)ᶜ ≤ δ := by
    obtain ⟨m,N,h⟩ := htight δ hd
    exact ⟨m,N,fun n => h _ (ha _) (hk (n+k) (by omega)) _ (hp _)⟩
  obtain ⟨v,hv,hw,he⟩ := WeakConv.weak_of_char (ν := u) tight cs_dense (c := char ν)
    (fun f hf => (h.char_limit hi ha ht hp hf).comp (tendsto_add_atTop_nat k))
  have eq : v = ν := WeakConv.ext_dense cs_dense he
  subst v
  intro G
  exact (tendsto_add_atTop_iff_nat (f := fun n => ∫ φ, G φ ∂(π n)) k).mp (hw G)

end
end ConformalPhi4.Flow.FC.UV
