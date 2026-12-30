import ConformalQFT.PatchRead

/-! The limiting equations for the quartic and mass coordinates.
The normalization of the two integrals is that of the continuum step. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open scoped ENNReal SchwartzMap FourierTransform Real
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500
set_option Elab.async false

def continuumCov (F : ℝ → ℝ) (s : ℝ) : Cov :=
  ⟨low F s ∘ DCutoff.euclid,low F s ∘ DCutoff.euclid⟩

def continuumProbe (F : ℝ → ℝ) (s : ℝ) (L : ℕ) (P : Measure Sm) (v : Moving.Bulk) :
    Coefficients :=
  fun X => extractR P (restrict X) (v.R X) v.g v.m
    ((L:ℝ)^(-(2*((3-2*s)/2)))*(continuumCov F s).Cp 0)

lemma continuum_power (F : ℝ → ℝ) (s : ℝ) (L j : ℕ) (x : E3) :
    covariancePower L ((3-2*s)/2) (continuumCov F s) j x =
      limitAdded F s L j (DCutoff.euclid x) := by
  simp only [covariancePower,continuumCov,Function.comp_apply,map_smul,limitAdded,
    show 2*((3-2*s)/2) = 3-2*s by ring]

lemma continuum_integral (F : ℝ → ℝ) (s : ℝ) (L j : ℕ) :
    (∫ y, covariancePower L ((3-2*s)/2) (continuumCov F s) j y) = ∫ y, limitAdded F s L j y := by
  simp_rw [continuum_power]
  exact (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    DCutoff.euclid.toHomeomorph.measurableEmbedding _

variable {ι : Type} {l : Filter ι} {k : ι → ℕ}
    {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {L : ℕ} {s ε : ℝ}

lemma zero_limit (F : 𝓢(ℝ,ℝ)) (he : s ∈ Ioc (3/4:ℝ) (4/5)) (hl : 1 < (L:ℝ))
    (ht : Tendsto k l atTop) :
    Tendsto (fun i => Shell.covariance F s ((3-2*s)/2) L (k i) 0) l
      (𝓝 ((continuumCov F s).C 0)) := by
  have h := covariance_limit F ⟨he.1.le,he.2⟩ hl (z := fun _ => 0) (x := 0) tendsto_id
    (by simp only [siteAt,show embed 0 = 0 by ext i; simp [embed],smul_zero]; exact tendsto_const_nhds)
  simpa only [continuumCov,Function.comp_def,id_eq,low,map_zero] using h.comp ht

include hB hF hn in
lemma integral_limit (he : s ∈ Ioc (3/4:ℝ) (4/5)) (hl : 1 < (L:ℝ))
    (ht : Tendsto k l atTop) (j : ℕ) :
    Tendsto (fun i => localIntegral F s L (k i) j) l
      (𝓝 (∫ y, covariancePower L ((3-2*s)/2) (continuumCov F s) j y)) := by
  obtain ⟨C,_,H⟩ := integral_comparison hB hF hn (by exact_mod_cast hl.le : 1 ≤ L) j
  rw [continuum_integral,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun i => C * spacing L (k i)) (fun _ => dist_nonneg)
    (fun i => by rw [Real.dist_eq]; exact H s he (k i)) ?_
  simpa only [spacing,mul_zero,Function.comp_def,Pi.inv_apply] using
    (((tendsto_pow_atTop_atTop_of_one_lt hl).comp ht).inv_tendsto_atTop.const_mul C)

include hB hF hn in
theorem coupling_limit (he : s ∈ Ioc (3/4:ℝ) (4/5)) (hl : 1 < (L:ℝ))
    (ht : Tendsto k l atTop)
    {g m : ι → ℂ} {g' m' : ℂ} {a : ι → Coefficients} {a' : Coefficients}
    (hg : Tendsto g l (𝓝 g')) (hm : Tendsto m l (𝓝 m'))
    (ha : ∀ X, IsPoly L 0 X → ∀ j, Tendsto (fun i => a i X j) l (𝓝 (a' X j))) :
    Tendsto (fun i => meshCouplings F s L (k i) (g i) (m i) (a i)) l
      (𝓝 (nextCouplings L ((3-2*s)/2) (continuumCov F s) g' m' a')) := by
  let d := (3-2*s)/2
  have hx : 1 ≤ L := by exact_mod_cast hl.le
  have hsum (j) := tendsto_finsetSum (sm L FSp.Δ₀)
    fun X hX => ha X ((mem_sm_iff hx).mp hX).1 j
  have hi (j) := integral_limit hB hF hn he hl ht j
  have hcov := zero_limit F he hl ((tendsto_add_atTop_nat 1).comp ht)
  have h₁ := hg.const_mul (scalePower L d 4)
  have h₂ := hm.const_mul (scalePower L d 2)
  have hg' := (hsum 0).const_mul (scalePower L d 4)
  have hm' := (hsum 1).const_mul (scalePower L d 2)
  have h₃ := Complex.continuous_ofReal.continuousAt.tendsto.comp (hi 2)
  have h₄ := Complex.continuous_ofReal.continuousAt.tendsto.comp (hi 3)
  have h₅ := Complex.continuous_ofReal.continuousAt.tendsto.comp hcov
  have hh := ((h₁.sub ((h₃.const_mul 36).mul (h₁.pow 2))).sub hg').prodMk_nhds
    (((h₂.sub ((h₄.const_mul 48).mul (h₁.pow 2))).sub hm').sub ((h₅.const_mul 6).mul hg'))
  simpa only [meshCouplings,nextCouplings,scalePower,Nat.cast_ofNat,Function.comp_def,
    Complex.ofReal_mul,Complex.ofReal_ofNat,a₂,a₃,d,id_eq] using! hh

include hr hB hF in
theorem probe_limit :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ {L : ℕ} (ho : Odd L) (_hl : 1 < (L:ℝ))
      {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) {c : ℝ},
    let w := actual hs hn ho he κ c
    1 ≤ (w.late 0).h →
    ∀ {P : Measure Sm} [IsProbabilityMeasure P],
    Shell.Gaussian (Shell.limitKernel F (power ε) (Ioc 1 L)) P →
    ∀ {ι : Type} {l : Filter ι} [l.NeBot] {k : ι → ℕ}, Tendsto k l atTop →
    ∀ {N g m : ℝ}, w.CriticalOrbit N g m → ∀ {v : Moving.Bulk}, v.InRange (w.late 0) →
    Approaches l (fun i => w.run g m (k i)) v →
    ∀ X, IsPoly L 0 X → ∀ j,
      Tendsto (fun i => probes (w.run g m (k i)) (w.P (k i)) (Contour.ct F ε L (k i)) X j) l
        (𝓝 (continuumProbe F (power ε) L P v X j)) := by
  obtain ⟨κ₀,hκ₀,H⟩ := patch_cost hs hr hB hF hn
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ hk L ho hl ε he c w hh P hprob hP ι l hl' k ht N g m hcrit v hv hlim X hx j
  let s := w.late 0
  have hr' := hv.2.2.2.2.1
  obtain ⟨A,hA⟩ := hr'.regular X hx
  have hC : 0 ≤ 1/4*s.f := mul_nonneg (by norm_num) (Stage.f_pos (s := s) he.1).le
  have hi (n) := (H κ hk hl he X hx.2 n).2.2
  have hct := (zero_limit F (power_interval he) hl ((tendsto_add_atTop_nat 1).comp ht)).const_mul
    ((L:ℝ)^(-(2*scalingDimension ε)))
  have hb : ∀ᶠ i in l, WeakJet.Bounded s.h κ (1/4*s.f) ((w.run g m (k i)).R X) := by
    filter_upwards [ht.eventually hcrit.2.2.2] with i h
    exact ⟨h.1.2.2.2 X hx,(le_polymerNorm ho.pos le_rfl hx _).trans h.2.2.2.1⟩
  have hfin : fieldNorm s.h κ (v.R X) ≠ ⊤ :=
    ne_top_of_le_ne_top hr'.field (le_polymerNorm ho.pos le_rfl hx _)
  unfold continuumProbe
  rw [Contour.dimension]
  refine read_limit hs hr hB hF hn he hl hP ht (zero_lt_one.trans_le hh) hk.1 hC hb
    (hlim.2.2 X) ⟨BMS.Order.nine.symm A,hA⟩ hfin hi hlim.1 hlim.2.1 ?_ j
  simp only [Contour.ct,Contour.cov]
  simpa only [Function.comp_def,Contour.dimension] using! hct

end
end ConformalQFT.Lattice.Mesh
