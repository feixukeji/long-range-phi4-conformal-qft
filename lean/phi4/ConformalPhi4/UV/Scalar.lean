import ConformalPhi4.UV.Stationary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! §8 的两个标量估计。由二次界建立等度连续性并将固定检验的
比较提升到共同紧支的检验族。 -/
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
namespace ConformalPhi4.Flow.FC.UV
open DCutoff Limit BMS
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

lemma phase_dist (x y : ℝ) :
    ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ ≤ |x-y| := by
  have he : (Complex.exp (Complex.I * (↑(x-y) : ℂ)) - 1) * Complex.exp (y * Complex.I) =
      Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I) := by
    rw [sub_mul,one_mul,← Complex.exp_add,Complex.ofReal_sub]
    congr 2; ring
  rw [← he,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma normalized_near {f g : Test} {R M t : ℝ}
    (hf : BoundedTest R M f) (hg : BoundedTest R M g) (ht : 0 < t)
    (h : Limit.Near t f g) : BoundedTest R 1 (t⁻¹ • (f-g)) := by
  refine ⟨closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall,zero_le_one,?_⟩
  · by_contra hn
    have h₁ := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport f from fun he => hn (hf.1 he))
    have h₂ := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport g from fun he => hn (hg.1 he))
    exact hx (by simp [h₁,h₂])
  intro a ha x
  rw [show raw (t⁻¹ • (f-g)) = t⁻¹ • (raw f-raw g) from rfl,map_smul,map_sub]
  change |t⁻¹ * ((pa a (raw f) : E3 → ℝ) x - (pa a (raw g) : E3 → ℝ) x)| ≤ 1
  rw [abs_mul,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht,mul_one]
  exact h a ha x

theorem char_near {π : Law} [IsProbabilityMeasure π] {f g : Test} {t B : ℝ}
    (ht : 0 < t) (hB : 0 ≤ B) (h : Quadratic π (t⁻¹ • (f-g)) B) :
    dist (char π f) (char π g) ≤ t*(1+2*B) := by
  have hI (p : Test) : Integrable (fun φ : Field R3 => Complex.exp (φ p * Complex.I)) π :=
    Integrable.of_bound (WeakConv.cexp_cont p).aestronglyMeasurable 1
      (ae_of_all _ (WeakConv.cexp_norm p))
  obtain ⟨hi,hb⟩ := h.first hB
  rw [dist_eq_norm,char,char,← integral_sub (hI _) (hI _)]
  refine (norm_integral_le_of_norm_le (hi.const_mul t) (ae_of_all _ fun φ => ?_)).trans ?_
  · rw [map_smul,smul_eq_mul,map_sub,abs_mul,abs_of_pos (inv_pos.mpr ht),
      ← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]
    exact phase_dist _ _
  · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hb ht.le

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e} {ν : Law}

/-- 只要求对每个固定紧支检验作比较。 -/
def PointComparison (H : Ready W w e) (O : Orbit P e) (ν : Law) :=
  ∀ f : Test, HasCompactSupport f → ∀ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ᶠ j in atTop,
    dist (finiteChar (H.volumeData O) (fU (scalingDimension e) ((P.L:ℝ)^n)⁻¹ f) j)
      (char ν f) ≤ δ

/-- 在有限胞腔积分上只需控制一个二次差分。t 的邻域可依赖于 a、f。 -/
def BoxQuadratic (H : Ready W w e) (O : Orbit P e) :=
  ∀ R M : ℝ, 0 ≤ M → ∃ C ≥ (0:ℝ), ∀ a ∈ Ioc (0:ℝ) 1,
    ∀ f : Test, BoundedTest R M f → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ j in atTop,
      1 - (finiteChar (H.volumeData O) (fU (scalingDimension e) (a*N.ℓ) (t • f)) j).re ≤ C*t^2

theorem BoxQuadratic.transfer (h : BoxQuadratic H O) (R M : ℝ) (hm : 0 ≤ M) :
    ∃ C ≥ (0:ℝ), ∀ (a : ℝ) (ha : 0 < a), a ≤ 1 → ∀ π,
      IR (scalingDimension e) ρ O.g O.m ha π →
      ∀ f : Test, BoundedTest R M f → Quadratic π f C := by
  obtain ⟨C,hc,h⟩ := h R M hm
  refine ⟨C,hc,fun a ha h₁ π hπ f hf => ?_⟩
  filter_upwards [h a ⟨ha,h₁⟩ f hf] with t ht
  have hs : HasCompactSupport (t • f : Test) :=
    HasCompactSupport.smul_left (f := fun _ => t) hf.compact
  have hu := (Complex.continuous_re.tendsto _).comp (hπ.box_limit H O hs)
  exact le_of_tendsto (hu.const_sub 1) ht

theorem BoxQuadratic.moment (h : BoxQuadratic H O) : UniformMoment O := by
  obtain ⟨M,hM,ht⟩ := dTest_bounded
  obtain ⟨C,hc,h⟩ := h.transfer 1 M hM
  exact ⟨1+C,by positivity,fun a ha h₁ π hπ =>
    hπ.localMoment (H.hasData O ha) hc fun i =>
      h a ha h₁ π hπ _ (ht i _ (le_of_eq (abs_of_pos (by positivity))))⟩

def mesh (P : Plan N) (n : ℕ) := ((P.L:ℝ)^n)⁻¹ / N.ℓ

lemma mesh_pos (P : Plan N) (n : ℕ) : 0 < mesh P n :=
  div_pos (inv_pos.mpr (pow_pos (zero_lt_one.trans P.L1) n)) N.length

lemma mesh_zero (P : Plan N) : Tendsto (mesh P) atTop (𝓝 0) := by
  simpa only [zero_div] using!
    ((tendsto_pow_atTop_atTop_of_one_lt P.L1).inv_tendsto_atTop.div_const N.ℓ)

variable {π : ℕ → Law}

def MeshLaw (O : Orbit P e) (π : ℕ → Law) :=
  ∀ n, IR (scalingDimension e) ρ O.g O.m (mesh_pos P n) (π n)

theorem MeshLaw.limit (h : MeshLaw O π) (H : Ready W w e) (n : ℕ) {f : Test}
    (hf : HasCompactSupport f) :
    Tendsto (finiteChar (H.volumeData O) (fU (scalingDimension e) ((P.L:ℝ)^n)⁻¹ f))
      atTop (𝓝 (char (π n) f)) := by
  have ht := (h n).box_limit H O hf
  rw [mesh,div_mul_cancel₀ _ N.length.ne'] at ht
  exact ht

theorem PointComparison.tendsto (h : PointComparison H O ν) (hp : MeshLaw O π)
    {f : Test} (hf : HasCompactSupport f) :
    Tendsto (fun n => char (π n) f) atTop (𝓝 (char ν f)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [h f hf _ (half_pos hδ)] with n hn
  exact (le_of_tendsto ((hp.limit H n hf).dist tendsto_const_nhds) hn).trans_lt (half_lt_self hδ)

theorem PointComparison.uniform (h : PointComparison H O ν) (hq : BoxQuadratic H O) :
    GridComparison H O ν := by
  choose π hp using fun n => weak_limit_of_theoremFData (H.hasData O (mesh_pos P n))
  have hπ : MeshLaw O π := hp
  intro S hs δ hδ
  obtain ⟨R,M,hm,hb⟩ := hs.bounds
  obtain ⟨B,hB,hq⟩ := hq.transfer R 1 zero_le_one
  let t := δ/(4*(1+2*B))
  have ht : 0 < t := by unfold t; positivity
  have he : t*(1+2*B) = δ/4 := by unfold t; field_simp
  obtain ⟨s,hsub,hnet⟩ := test_net hm hb ht
  have hlim f (hf : f ∈ S) := h.tendsto hπ (hb f hf).1.compact
  have near (f) (hf : f ∈ S) (g) (hg : g ∈ S) (hn : Limit.Near t f g) (n : ℕ)
      (ha : mesh P n ≤ 1) : dist (char (π n) f) (char (π n) g) ≤ δ/4 := by
    have := (hπ n).1
    exact (char_near ht hB (hq _ _ ha _ (hπ n) _
      (normalized_near (hb f hf).1 (hb g hg).1 ht hn))).trans_eq he
  have hsmall := (mesh_zero P).eventually_le_const one_pos
  have hu : ∀ᶠ n in atTop, ∀ g ∈ s, dist (char (π n) g) (char ν g) < δ/4 :=
    (eventually_all_finset s).mpr fun g hg =>
      Metric.tendsto_nhds.mp (hlim g (hsub g hg)) _ (by positivity)
  filter_upwards [hsmall,hu] with n ha hn
  intro f hf
  obtain ⟨g,hg,hfg⟩ := hnet f hf
  have hg' := hsub g hg
  have h₁ : dist (char ν f) (char ν g) ≤ δ/4 :=
    le_of_tendsto ((hlim f hf).dist (hlim g hg')) (hsmall.mono (near f hf g hg' hfg))
  have h₂ := near f hf g hg' hfg n ha
  have h₃ := hn g hg
  have h₄ := dist_triangle4 (char (π n) f) (char (π n) g) (char ν g) (char ν f)
  rw [dist_comm (char ν g)] at h₄
  have hl : dist (char (π n) f) (char ν f) < δ := by linarith only [h₁,h₂,h₃,h₄,hδ]
  exact ((hπ.limit H n (hb f hf).1.compact).dist tendsto_const_nhds).eventually_le_const hl

theorem PointComparison.atCoupling (h : PointComparison H O ν) (hq : BoxQuadratic H O)
    (hi : DScale (scalingDimension e) ν) (hν : IsProbabilityMeasure ν) :
    AtCoupling (scalingDimension e) ρ O.g O.m ν :=
  (h.uniform hq).atCoupling hi hν (hq.moment.tight H)

end
end ConformalPhi4.Flow.FC.UV
