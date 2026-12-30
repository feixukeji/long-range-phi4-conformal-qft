import ConformalQFT.MovingLimit
import ConformalPhi4.BMS.Estimates
import ConformalPhi4.BMSBudgetScalar

/-! Selection of the constants for the limiting continuum map. The
weighted norm and the covariance bounds are fixed before the block size. -/
namespace ConformalQFT.Lattice.Moving
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Mesh
open scoped ENNReal SchwartzMap FourierTransform Real
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 7500
set_option Elab.async false

def System.Equilibrium (S : System) :=
  let s := power S.ε
  let D := continuumCov S.F s
  ∃ (u : 𝓢(R3,ℝ)) (P : Measure Sm) (r w : WeightedKernels) (v : Bulk),
    (∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (Shell.profile S.F s ‖p‖ : ℂ)) ∧
    (∀ x, 1/128 ≤ ‖x‖ → u x = 0) ∧ (∀ x, 0 ≤ u x) ∧
    Shell.Gaussian (Band.band S.F s S.L) P ∧ CovarianceKernels S.L S.ε D r ∧
    RepresentsKernel S.F s u w ∧ v.InRange (S.late 0) ∧ 0 < v.g.re ∧
    transition S.odd S.ε D P r (v.input w) = v.input w ∧
    ∀ N g m, S.CriticalOrbit N g m → Approaches atTop (S.run g m) v

lemma linear_small (K : ℝ) :
    ∀ᶠ L : ℕ in atTop, 65536 ≤ (L:ℝ) ∧
      K * (L:ℝ)^(-(2/5):ℝ) ≤ (L:ℝ)^(-(1/4):ℝ)/8 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(3/20:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/20)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (8*K)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 65536)]
    with L h hL
  have hp : 0 < (L:ℝ) := by linarith
  refine ⟨hL,?_⟩
  rw [Real.rpow_neg hp.le (2/5),← div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos hp _),
    div_mul_eq_mul_div,← Real.rpow_add hp,show (-(1/4)+2/5:ℝ) = 3/20 by norm_num]
  linarith

lemma radius_one {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (ht : b ≤ c^4) : 1 ≤ activityRadius c b := by
  rw [activityRadius,Real.rpow_neg hb.le,← div_eq_mul_inv,
    one_le_div (Real.rpow_pos_of_pos hb _)]
  refine (Real.rpow_le_rpow hb.le ht (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq ?_
  rw [← Real.rpow_natCast,← Real.rpow_mul hc.le]
  norm_num

lemma autonomous_coefficient {s : RG} {F : ℝ → ℝ} (J : s.Shell)
    (hd : J.D.cov = continuumCov F (power s.ε)) (hb : s.gbar = fixed F s.L s.ε) :
    s.q - 1 = s.q ^ 2 * J.av * s.gbar := by
  have he : J.av = coefficient F s.L s.ε := by
    rw [RG.Shell.av,hd,RG.d,← Contour.dimension,continuum_integral]
    rfl
  have hne : drift F s.L s.ε ≠ 0 := by
    intro h
    have hg := s.gp
    rw [hb,fixed,h,div_zero] at hg
    exact lt_irrefl _ hg
  have ht : s.q ^ 2 * J.av = drift F s.L s.ε := by
    rw [he,drift,mul_comm (2:ℝ) s.ε,Real.rpow_mul (Nat.cast_nonneg s.L),Real.rpow_two]
  rw [ht,hb,fixed,mul_div_cancel₀ _ hne]

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hpos : ∀ x, 0 ≤ B x)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)

include hpos hr hB hF in
theorem equilibrium {H : ℝ} (hH : 1 ≤ H) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∃ c₀ > (0:ℝ), ∀ c ∈ Ioc 0 c₀,
    ∀ᶠ L : ℕ in atTop, ∀ ho : Odd L, ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∀ he : ε ∈ Ioc (0:ℝ) (1/5), (L:ℝ)^ε ≤ 4/3 →
    ε/H ≤ fixed F L ε → fixed F L ε ≤ H*ε →
    ∀ {N g m : ℝ}, (actual hs hn ho he κ c).CriticalOrbit N g m →
      1 ≤ ((actual hs hn ho he κ c).late 0).h ∧ (actual hs hn ho he κ c).Equilibrium := by
  obtain ⟨K₁,h₁,Hdata⟩ := Band.covariance_data F 6
  obtain ⟨W,hW,Hw⟩ := weighted_exists hB hF hn
  obtain ⟨V,hV,HE⟩ := bmsEstimates.estimates K₁ h₁
  let cw := 8*V + 4*W
  have hcw : 0 < cw := by unfold cw; positivity
  let lo := H⁻¹
  have hHp := zero_lt_one.trans_le hH
  have hlo : 0 < lo := inv_pos.mpr hHp
  let A := max H (max (2*cw) (2/lo^(3:ℝ)))
  have hA : 0 < A := hHp.trans_le (le_max_left ..)
  have ha (p : ℝ) (hp : p ∈ Icc (0:ℝ) 3) : 2 ≤ A * lo^p := by
    have ht : 2/lo^(3:ℝ) ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
    exact ((div_le_iff₀ (Real.rpow_pos_of_pos hlo _)).mp ht).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hlo
        (inv_le_one_of_one_le₀ hH) hp.2) hA.le)
  obtain ⟨a,ha₀,ea⟩ := HE 6 (by decide) A hA
  let p := patch_cost hs hr hB hF hn
  let q := probe_limit hs hr hB hF hn
  refine ⟨min a (min p.choose q.choose),lt_min ha₀ (lt_min p.choose_spec.1 q.choose_spec.1),?_⟩
  intro κ hk
  obtain ⟨ha₁,hp,hq⟩ := (show κ ≤ a ∧ κ ≤ p.choose ∧ κ ≤ q.choose by
    simpa only [le_min_iff] using hk.2)
  obtain ⟨κ',hk',_,hc'⟩ := ea κ ⟨hk.1,ha₁⟩
  obtain ⟨c₀,hc₀,Hc⟩ := hc' κ' ⟨hk',le_rfl⟩
  refine ⟨c₀,hc₀,?_⟩
  intro c hc
  obtain ⟨K₀,h₀,_,_,H₀⟩ := Hc c c hc.1 le_rfl hc.2
  obtain ⟨L₀,_,HL⟩ := H₀ 0
  filter_upwards [eventually_ge_atTop L₀,linear_small K₀] with L hL hlin ho
  have hl : 1 < (L:ℝ) := by linarith [hlin.1]
  obtain ⟨Cₗ,hCl,cₗ,_,es,_,er,_,Hη⟩ := HL L ho hL
  obtain ⟨e,he',_,_,_,E⟩ := Hη ηB (by constructor <;> norm_num [ηB])
  let D := max (K₀ * (L:ℝ)^(3/2:ℝ)) (K₀*Real.log L)
  have hD : 0 ≤ D := le_trans (by positivity) (le_max_left ..)
  let A₁ := orbitK H K₀ K₁
  let A₂ := orbitC H K₀ K₁ D
  obtain ⟨e',he'',hsmall⟩ := exists_small L (max (4*A₁) A₂) A₂ hl.le
  have hc₁ := hc.1
  filter_upwards [Ioc_mem_nhdsGT he',Ioc_mem_nhdsGT he'',
    Ioc_mem_nhdsGT (by positivity : 0 < c^4/H),eventually_smallBoxCost hlo H Cₗ D L ho.pos]
    with ε hε hε' hec hcost he hpow hb hb' N g m hcrit
  let b := fixed F L ε
  have hbp : 0 < b := (div_pos he.1 hHp).trans_le hb
  have hh : 1 ≤ activityRadius c b :=
    radius_one hc.1 hbp (hb'.trans ((le_div_iff₀' hHp).mp hec.2))
  refine ⟨hh,?_⟩
  let s : RG := ⟨6,by decide,L,ho,ε,he.1,b,hbp,K₁,K₀,Cₗ,A,κ,κ',c,cₗ,es,er,0,cw,hcw⟩
  have hs' : (six s).Scales lo H D :=
    ⟨hlo,by rwa [show lo * (six s).ε = ε/H from (div_eq_inv_mul ε H).symm],hb',he.2,
      hlin.1,hpow.trans (by norm_num),h₀,hCl,h₁,hD,
      (le_max_left ..).trans (le_max_right ..),ha,hlin.2,hcost⟩
  have hpi := power_interval he
  obtain ⟨u,hup,hz,_,hu⟩ := Shell.profile_shape hpos hB hF (s := power ε)
    ⟨by linarith [hpi.1],by linarith [hpi.2]⟩
  obtain ⟨d,hd,_,M,hP⟩ := Hdata ε he u hu hz L hl.le
  obtain ⟨w,hw,hwn,hwr⟩ := Hw _ hpi u hu hz
  have hbA : b ≤ A*ε := hb'.trans (mul_le_mul_of_nonneg_right (le_max_left ..) he.1.le)
  obtain ⟨hlocal,hstep⟩ := E ε hε b ⟨hbp,hbA⟩ c ⟨le_rfl,le_rfl⟩ d M
  obtain ⟨r,hv,hvn⟩ := (hlocal 1 one_pos).vBound
  let J : (six s).Shell :=
    ⟨d,M,r,hv,hvn.trans (show V ≤ cw/8 by unfold cw; linarith),hstep⟩
  have heq : J.D.cov = continuumCov F (power (six s).ε) := hd
  have hbudget := hs'.budget (autonomous_coefficient J heq rfl)
    ((J.coefficients hs'.box).1.trans (le_max_right ..)) (le_max_left ..)
  obtain ⟨v,hv',_,hstat,hlim⟩ := common_limit (s := s) hs hr hB hF hn hu hz he hl hw
    ⟨hk.1,hp⟩ ⟨hk.1,hq⟩ J hd hP rfl hh hwr
    (hwn.trans (show W ≤ 1/4*cw by unfold cw; linarith)) hbudget
    (hsmall ε he.1 hε'.2) hcrit
  have hg : 0 < v.g.re := Bulk.positive hv' (by
    change 1/4*(six s).a < (six s).gbar
    linarith [hs'.box.quartic,(six s).gp])
  refine ⟨u,M.P,r,w,v,hu,hz,hup,hP,?_,hw,hv',hg,?_,hlim⟩
  · rw [hd] at hv
    exact hv
  · change transition ho ε (continuumCov F (power ε)) M.P r (v.input w) = _
    rw [← hd]
    exact hstat

end
end ConformalQFT.Lattice.Moving
