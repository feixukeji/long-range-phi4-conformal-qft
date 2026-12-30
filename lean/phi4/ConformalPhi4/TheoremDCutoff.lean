import ConformalPhi4.TheoremDStatement
import ConformalPhi4.BMSGaussianSymmetry
import ConformalPhi4.WeakConv

/-! §8.1 截断律的唯一性与重标度。 -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped SchwartzMap

namespace ConformalPhi4.Flow.FC.DCutoff

variable {D : DCutoff} {Δ g μ : ℝ} {L M N m q : ℕ} {γ γ' : Measure Sm}
  {ν ν' : Measure (Field R3)}

theorem rescale_P (D : DCutoff) (Δ : ℝ) (hL : 1 ≤ L) (N m : ℕ) (x : R3) :
    (((L:ℝ)^N)^Δ)^2 * D.P Δ ((L:ℝ)^(N+m))⁻¹ 1 ((L:ℝ)^N • x) =
      D.P Δ ((L:ℝ)^m)⁻¹ ((L:ℝ)^N) x := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hp := zero_lt_one.trans_le hl
  have ht := pow_pos hp N
  have h := Cov141.PU_scale (p := 2*Δ) (u := D.u) (inv_pos.mpr ht)
    (s := ((L:ℝ)^(N+m))⁻¹) (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hl)) x
  have he : ((L:ℝ)^(N+m))⁻¹ / ((L:ℝ)^N)⁻¹ = ((L:ℝ)^m)⁻¹ := by
    rw [pow_add]; field_simp
  rw [he,one_div,inv_inv,Real.inv_rpow ht.le, Real.rpow_neg ht.le,inv_inv] at h
  rw [← Real.rpow_mul_natCast ht.le,show Δ * ↑(2:ℕ) = 2*Δ by push_cast; ring]
  exact h

/-- 在裸高斯律下，重标度后的协方差是 P_{L^(-m),L^N} 的周期和。 -/
theorem Gaussian.rescaled_covariance (h : D.Gaussian Δ L (N+m) q γ) (hL : 1 ≤ L) (x y : R3) :
    let Λ := (L:ℝ)^N
    (∫ φ, (Λ^Δ * eval φ (Λ • x)) * (Λ^Δ * eval φ (Λ • y)) ∂γ) =
      ∑' z : Fin 3 → ℤ, D.P Δ ((L:ℝ)^m)⁻¹ Λ (x-y + shift (side L m q) z) := by
  intro Λ
  have he (φ) : (Λ^Δ * eval φ (Λ • x)) * (Λ^Δ * eval φ (Λ • y)) =
      (Λ^Δ)^2 * (eval φ (Λ • x) * eval φ (Λ • y)) := by ring
  simp_rw [he]
  rw [integral_const_mul,h.2.2.2.1,← tsum_mul_left]
  refine tsum_congr fun z => ?_
  have hx : Λ • x - Λ • y + shift (side L (N+m) q) z =
      Λ • (x - y + shift (side L m q) z) := by
    rw [smul_add,smul_sub,shift,shift,smul_smul]
    congr 2
    unfold side Λ
    rw [pow_add]; ring
  rw [hx]
  exact D.rescale_P Δ hL N m _

theorem Gaussian.unique (h : D.Gaussian Δ L M q γ) (h' : D.Gaussian Δ L M q γ') : γ = γ' := by
  let j := fun x : E3 => (WithLp.toLp 2 x : R3)
  exact BMS.centeredGaussianSm_ext (h.2.1.comp_right j) (h'.2.1.comp_right j)
    (fun x => h.2.2.1 (j x)) (fun x => h'.2.2.1 (j x))
    (fun x y => (h.2.2.2.1 (j x) (j y)).trans (h'.2.2.2.1 (j x) (j y)).symm)

/-- γ 和推前 T 的选取不影响截断律。 -/
theorem IsCut.unique (h : D.IsCut Δ g μ L N m q ν) (h' : D.IsCut Δ g μ L N m q ν') :
    ν = ν' := by
  obtain ⟨γ,T,hγ,_,hT,_,_,rfl⟩ := h
  obtain ⟨γ',T',hγ',_,hT',_,_,rfl⟩ := h'
  obtain rfl := hγ.unique hγ'
  refine Measure.map_congr ((tilted_absolutelyContinuous _ _).ae_le ?_)
  filter_upwards [hT,hT'] with φ hφ hφ'
  exact ContinuousLinearMap.ext fun f => (hφ f).trans (hφ' f).symm

private theorem weak_unique {ι : Type*} {l : Filter ι} [l.NeBot] {a : ι → Measure (Field R3)}
    (ha : ∀ i, IsProbabilityMeasure (a i)) (hν : IsProbabilityMeasure ν)
    (hν' : IsProbabilityMeasure ν') (h : WeakLim a l ν) (h' : WeakLim a l ν') : ν = ν' := by
  let p : ι → ProbabilityMeasure (Field R3) := fun i => ⟨a i,ha i⟩
  have ht : Tendsto p l (𝓝 (⟨ν,hν⟩ : ProbabilityMeasure (Field R3))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr h
  have ht' : Tendsto p l (𝓝 (⟨ν',hν'⟩ : ProbabilityMeasure (Field R3))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr h'
  exact FieldBorel.ext_charFun fun f =>
    tendsto_nhds_unique (((WeakConv.char_meas_cont f).tendsto _).comp ht)
      (((WeakConv.char_meas_cont f).tendsto _).comp ht')

/-- 同一裸耦合、质量与尺度参数下，两级极限唯一。 -/
theorem IsLimit.unique (h : D.IsLimit Δ g μ L ν) (h' : D.IsLimit Δ g μ L ν') : ν = ν' := by
  obtain ⟨c,v,hc,hv,hν,hl⟩ := h
  obtain ⟨c',v',hc',hv',hν',hl'⟩ := h'
  have ec : c = c' := funext fun N => funext fun m => funext fun q =>
    (hc N m q).unique (hc' N m q)
  subst c'
  have ev : v = v' := by
    funext N m
    refine weak_unique (fun q => ?_) (hv N m).1 (hv' N m).1 (hv N m).2 (hv' N m).2
    obtain ⟨_,_,_,_,_,_,hp,_⟩ := hc N m q
    exact hp
  subst v'
  exact weak_unique (fun p : ℕ × ℕ => (hv p.1 p.2).1) hν hν' hl hl'

end ConformalPhi4.Flow.FC.DCutoff
