import ConformalPhi4.Volume.TwoBand

/-! The true finite-volume ratio reduces to the post-shift expression
with the same denominator. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Classical
open Tiling
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m : ℝ} {A : D.Dynamics P ε} {f : Limit.Test} {H : Sm} {B : Finset Blk}
    {a n q : ℕ} {γ : Measure Sm} [NeZero P.L] {l : ℕ} {F G : Cylinder}

theorem bulkF_zero (A : D.Dynamics P ε) (g m : ℝ) (a : ℕ) [NeZero a] (φ : Sm) :
    bulkF A g m 0 a φ = (Real.exp (-D.V (scalingDimension ε) g m a φ) : ℂ) := by
  have eq : quartic A g m 0 = g := by
    change D.center P.L ε + (g-D.center P.L ε) = _; ring
  have em : massTerm A g m 0 = m := rfl
  rw [bulkF,density₀,siteWeight,eq,em,torusK_zero]
  exact bare_Z _ _ _ _ _

def wide (L q n l : ℕ) := sideAt L (sideAt L q l - 3) n

instance wideNe (L q n l : ℕ) [NeZero L] : NeZero (wide L q n l) :=
  sideAtNe _ _ _

omit [NeZero P.L] in
lemma wide_ge (hL : 1 ≤ P.L) (q n l : ℕ) : q+3 ≤ wide P.L q n l := by
  have h := sideAt_ge hL q l
  exact (show q+3 ≤ sideAt P.L q l-3+3 by omega).trans (sideAt_ge hL _ n)

theorem Front.ratio_cut (hr : Front A g m n F G)
    (room : MarkRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m) (hg : 0 < g)
    (hq : 29 ≤ q+3) (law : D.Gaussian (scalingDimension ε) P.L (n+l) q γ)
    {ν : Measure Sm} (hv : D.Gaussian (scalingDimension ε) P.L n (sideAt P.L q l-3) ν)
    (hf : HasCompactSupport f) (hs : Limit.IsShift D (scalingDimension ε) ((P.L:ℝ)^n) f H)
    (hh : CompactPath H)
    (hi : Integrable (sourced A n f F (wide P.L q n l)) γ) :
    (∫ φ, sourced A n f F (wide P.L q n l) φ ∂γ) /
      (∫ φ, Real.exp (-D.V (scalingDimension ε) g m (DCutoff.side P.L (n+l) q) φ) ∂γ : ℝ) =
      frontGain A n f ν * after A g m n l hh (f ∘ euclid) G q := by
  obtain ⟨μ,hμ⟩ := D.exists_gaussian (scalingDimension ε) P.odd.pos l q
  have := law.1
  have ha := hq.trans (sideAt_ge P.odd.pos q l)
  let z := emptyVac A g m (sideAt P.L q l-3) 0 n
  have hz : z ≠ 0 := emptyVac_ne A g m _ 0 n
  let W : Cylinder := fun a _ => dressed hh (f ∘ euclid) a (G a)
  have hn := two_band A law hμ hv (F := sourced A n f F) (G := W)
    (mul_ne_zero (frontGain_ne A n f ν) hz) hi (fun _ hp => hr.tilt ha hv hf hs hh hp)
  have hi' : Integrable (bulkF A g m 0 (wide P.L q n l)) γ := by
    rw [show bulkF A g m 0 (wide P.L q n l) = _ from funext (bulkF_zero A g m (wide P.L q n l))]
    exact (D.integrable_density hg (scalingDimension ε) m _).ofReal
  have hd := two_band A law hμ hv (F := bulkF A g m 0) (G := bulkF A g m n)
    hz hi' (fun _ hp => (front_bulk room he hc n).integral ha hp hv)
  simp_rw [bulkF_zero,sideAt_fine P.odd.pos] at hd
  rw [integral_complex_ofReal] at hd
  unfold wide
  erw [hn,hd]
  change frontGain A n f ν * z * _ / (z * _) = frontGain A n f ν * (run A q l (W (sideAt P.L q l)) / run A q l (bulkF A g m n (sideAt P.L q l)))
  rw [mul_comm _ z,mul_assoc,mul_div_mul_left _ _ hz,mul_div_assoc]

def leading (_A : D.Dynamics P ε) (n : ℕ) (f : Limit.Test) : ℂ :=
  Real.exp (quadratic (f ∘ euclid) (fineBand _A n) / 2)

theorem Front.limit (hr : Front A g m n F G)
    (room : MarkRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m) (hg : 0 < g)
    (hf : HasCompactSupport f) (hs : Limit.IsShift D (scalingDimension ε) ((P.L:ℝ)^n) f H)
    (hh : CompactPath H) {γ : ℕ → Measure Sm}
    (law : ∀ q, D.Gaussian (scalingDimension ε) P.L (n+l) q (γ q))
    {W : ℕ → Sm → ℂ} (hi : ∀ᶠ q in atTop, Integrable (W q) (γ q))
    (hw : ∀ᶠ q in atTop, ∀ φ ∈ periodicSet (DCutoff.side P.L (n+l) q),
      W q φ = sourced A n f F (wide P.L q n l) φ)
    {z : ℂ} (ht : Tendsto (after A g m n l hh (f ∘ euclid) G) atTop (𝓝 z)) :
    Tendsto (fun q => (∫ φ, W q φ ∂γ q) /
      (∫ φ, Real.exp (-D.V (scalingDimension ε) g m (DCutoff.side P.L (n+l) q) φ) ∂γ q : ℝ))
      atTop (𝓝 (leading A n f * z)) := by
  have hu : Tendsto (fun q => sideAt P.L q l) atTop atTop := tendsto_atTop_mono
    (fun q => (Nat.le_add_right q 3).trans (sideAt_ge P.odd.pos _ _)) tendsto_id
  refine (ht.const_mul _).congr' ?_
  filter_upwards [hi,hw,eventually_ge_atTop 26,hu.eventually (fine_variance A hf hs hh)]
    with q hi' hw' hq hv'
  obtain ⟨ν,hv⟩ := D.exists_gaussian (scalingDimension ε) P.odd.pos n (sideAt P.L q l-3)
  have hu' : W q =ᵐ[γ q] sourced A n f F (wide P.L q n l) :=
    (law q).2.2.2.2.mono hw'
  rw [integral_congr_ae hu',hr.ratio_cut room he hc hg (by omega) (law q) hv hf hs hh (hi'.congr hu'),
    frontGain,hv' ν hv]
  rfl

omit [NeZero P.L] in
lemma leading_eq (A : D.Dynamics P ε) (n l : ℕ) (hf : HasCompactSupport f) (z : ℂ) :
    leading A n f * (Complex.exp ((quadratic (f ∘ euclid) (band A l) : ℂ)/2) * z) =
    (Real.exp (Limit.variance D (scalingDimension ε) P.L n l f/2) : ℂ) * z := by
  rw [← mul_assoc,leading,variance_split A n l hf,add_div,Real.exp_add]
  push_cast
  rfl

end
end ConformalPhi4.Volume
