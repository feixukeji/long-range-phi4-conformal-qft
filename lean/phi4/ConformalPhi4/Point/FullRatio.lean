import ConformalPhi4.Point.FullShift

/-! 有限体积先作全带 Cameron–Martin 平移，再使用无源的前 n 层
重整化公式。余下 m 层的带源比值变成一个平移单位的无源读数。 -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Classical
open Tiling Dynamics
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m : ℝ} {A : D.Dynamics P ε} {f : Limit.Test} {H : Sm} {B : Finset Blk}
    {n q l : ℕ} {γ : Measure Sm} [NeZero P.L]

theorem shifted_ratio (room : MarkRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)
    (hg : 0 < g) (hq : 29 ≤ q+3) (law : D.Gaussian (scalingDimension ε) P.L (n+l) q γ)
    (hh : CompactPath H) (hi : Integrable (fun φ =>
      bulkF A g m 0 (wide P.L q n l) (φ + shrink A n (wrap (sideAt P.L q l) hh))) γ) :
    (∫ φ, bulkF A g m 0 (wide P.L q n l) (φ + shrink A n (wrap (sideAt P.L q l) hh)) ∂γ) /
      (∫ φ, Real.exp (-D.V (scalingDimension ε) g m (DCutoff.side P.L (n+l) q) φ) ∂γ : ℝ) =
      after A g m n l hh 0 (bulkF A g m n) q := by
  obtain ⟨μ,hμ⟩ := D.exists_gaussian (scalingDimension ε) P.odd.pos l q
  obtain ⟨ν,hν⟩ := D.exists_gaussian (scalingDimension ε) P.odd.pos n (sideAt P.L q l-3)
  have := law.1
  have ha := hq.trans (sideAt_ge P.odd.pos q l)
  let a := sideAt P.L q l
  let t := wrap a hh
  let z := emptyVac A g m (a-3) 0 n
  have hz : z ≠ 0 := emptyVac_ne A g m _ 0 n
  let W : Cylinder := fun b _ => dressed hh 0 b (bulkF A g m n b)
  let U : Cylinder := fun b _ φ => bulkF A g m 0 b (φ + shrink A n t)
  have hi' : Integrable (bulkF A g m 0 (wide P.L q n l)) γ := by
    rw [show bulkF A g m 0 (wide P.L q n l) = _ from funext (bulkF_zero A g m (wide P.L q n l))]
    exact (D.integrable_density hg (scalingDimension ε) m _).ofReal
  have hd := two_band A law hμ hν (F := bulkF A g m 0) (G := bulkF A g m n)
    hz hi' (fun _ hp => (front_bulk room he hc n).integral ha hp hν)
  have hn := two_band A law hμ hν (F := U) (G := W) hz hi (by
    intro φ hp hφ
    have hp' : φ + t ∈ periodicSet a :=
      fun x y => congrArg₂ (· + ·) (hp x y) (wrap_periodic hh x y)
    have heq (ζ) : U (wide P.L q n l) (shrink A n φ + ζ) =
        bulkF A g m 0 (wide P.L q n l) (shrink A n (φ+t) + ζ) := by
      unfold U
      rw [map_add,add_right_comm]
    change Integrable (fun ζ => U (wide P.L q n l) (shrink A n φ + ζ)) ν at hφ
    change (∫ ζ, U (wide P.L q n l) (shrink A n φ + ζ) ∂ν) = _
    simp_rw [heq] at hφ ⊢
    refine ((front_bulk room he hc n).integral ha hp' hν hφ).trans ?_
    simp [W,dressed,smearSource,z,t,a])
  simp_rw [bulkF_zero,sideAt_fine P.odd.pos] at hd
  rw [integral_complex_ofReal] at hd
  change (∫ φ, U (wide P.L q n l) φ ∂γ) / _ = _
  unfold wide
  rw [hn,hd,mul_div_mul_left _ _ hz]
  rfl

theorem full_ratio (room : MarkRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)
    (hg : 0 < g) (hq : 29 ≤ q+3) (law : D.Gaussian (scalingDimension ε) P.L (n+l) q γ)
    (hf : HasCompactSupport f) (hh : CompactPath (allShift A n l f)) :
    (∫ φ, sourced A n f (bulkF A g m 0) (wide P.L q n l) φ ∂γ) /
      (∫ φ, Real.exp (-D.V (scalingDimension ε) g m (DCutoff.side P.L (n+l) q) φ) ∂γ : ℝ) =
      frontGain A n f γ * after A g m n l hh 0 (bulkF A g m n) q := by
  have hi : Integrable (sourced A n f (bulkF A g m 0) (wide P.L q n l)) γ := by
    rw [show sourced A n f (bulkF A g m 0) (wide P.L q n l) = _ from
      (funext (gibbs_bulk A g m n l q f)).symm]
    exact (gibbs_integrable P.odd.pos hg law m _ (front_bc A n hf)).ofReal
  have ht := tilt_integral P.odd.pos law (front_bc A n hf) (full_cov A law hf hh)
    (F := bulkF A g m 0 (wide P.L q n l)) hi
  unfold sourced
  rw [ht.2,mul_div_assoc,shifted_ratio room he hc hg hq law hh ht.1]
  rfl

end
end ConformalPhi4.Volume

namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics FSp Limit
open Dynamics.Frame
set_option maxHeartbeats 2700000
set_option maxRecDepth 6000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
  {F : Dynamics.Frame A g μ C B} {ν : Law} {r m : ℕ}

def fullSeed (A : D.Dynamics P ε) (g μ : ℝ) (n m r : ℕ) (t : ℝ) :=
  Initial.translate A (allShift A n m (fixedTest D t))
    (EndPoint.unitMark A g μ n (EndPoint.blocks r))

theorem bracket_full (d : WardCase F U ν) (hr : (P.L:ℝ)^m + 2 ≤ (r:ℝ))
    (n : ℕ) (t : ℝ) :
    bracket D P ε d.data.vol n m t = finalValue A g μ n m 0 (fullSeed A g μ n m r t) := by
  let : NeZero P.L := ⟨P.odd.pos.ne'⟩
  let f := fixedTest D t
  have hf : HasCompactSupport f := fixed_cs D t
  have hh := allShift_confined A n m hr (fixed_support D t)
  obtain ⟨room,rt,he,hs,_⟩ := d.ready
  have ht := after_single room rt he F.critical n m (Initial.blocks_poly P.odd.pos r)
    hh (located_zero _)
  rw [show quadratic 0 (Volume.band A m) = 0 by simp [quadratic],
    Complex.ofReal_zero,zero_div,Complex.exp_zero,one_mul] at ht
  let Z := Real.exp (t^2 * freePart D P ε n m)
  have hu := (Complex.continuous_re.tendsto _).comp (ht.const_mul (Z:ℂ))
  rw [Complex.re_ofReal_mul] at hu
  have hw : Tendsto (fun q => Abstract.lap (d.data.cut n m q) f) atTop
      (𝓝 (Z * finalValue A g μ n m 0 (fullSeed A g μ n m r t))) := by
    rw [price_eq]
    refine hu.congr' ?_
    filter_upwards [all_variance A hf hh.compact,eventually_ge_atTop 26] with q hv hq
    let γ := d.data.gaussian n m q
    have law := d.data.law n m q
    have h₁ := full_ratio room he F.critical d.positive (by omega) law hf hh.compact
    rw [frontGain,hv γ law,show Limit.variance D (scalingDimension ε) P.L n m f / 2 =
      t^2 * freePart D P ε n m by exact variance_fixed ..] at h₁
    simp_rw [← gibbs_bulk] at h₁
    rw [integral_complex_ofReal,← Complex.ofReal_div] at h₁
    have h₂ := (cut_laplace P.odd.pos d.positive (d.data.witness n m q) law hf).2
    exact (congrArg Complex.re h₁.symm).trans h₂.symm
  have := (d.data.first n m).1
  have h (q) : IsProbabilityMeasure (d.data.cut n m q) := by
    obtain ⟨_,_,_,_,_,_,hp,_⟩ := d.data.witness n m q; exact hp
  have hc := cut_moments hs F.critical d.positive (d.data.witness n m)
  have hl := (hc.identify (d.data.first n m).2).2 f hf
  have hv := tendsto_nhds_unique (hc.2 f hf) hw
  change Abstract.lap _ f / Z = _
  rw [hl,hv,mul_div_cancel_left₀ _ (show Z ≠ 0 from (Real.exp_pos _).ne')]

lemma bracket_even (d : WardCase F U ν) (n m : ℕ) (t : ℝ) :
    bracket D P ε d.data.vol n m (-t) = bracket D P ε d.data.vol n m t := by
  have h (q) : IsProbabilityMeasure (d.data.cut n m q) := by
    obtain ⟨_,_,_,_,_,_,hp,_⟩ := d.data.witness n m q; exact hp
  have ht : Invariant (d.data.vol n m) flipTest :=
    Invariant.weak (u := d.data.cut n m) h (d.data.first n m).1 (d.data.first n m).2
      fun q => cut_flip P.odd.pos d.positive (d.data.witness n m q)
  rw [bracket,bracket,neg_sq,neg_smul,← ht.lap_eq (t • localTest D)]
  rfl

lemma bracket_zero (d : WardCase F U ν) (n m : ℕ) :
    bracket D P ε d.data.vol n m 0 = 1 := by
  have := (d.data.first n m).1
  simp [bracket,Abstract.lap]

theorem fourth_value (d : WardCase F U ν) (hr : (P.L:ℝ)^m + 2 ≤ (r:ℝ))
    (n : ℕ) :
    fourth (fun t => finalValue A g μ n m 0 (fullSeed A g μ n m r t)) =
      2 * (bracket D P ε d.data.vol n m 1 - 1 -
        4 * (bracket D P ε d.data.vol n m (1/2) - 1)) := by
  unfold fourth
  simp_rw [← bracket_full d hr,bracket_even d,bracket_zero d]
  ring

end
end ConformalPhi4.Point
