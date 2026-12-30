import ConformalQFT.BridgeCritical
import ConformalQFT.BridgeReference
import ConformalQFT.BridgeMarch

/-! # A single plan for the lattice limit and the two continuum decompositions

Choose the common block length before the bare interval and ε. The
mesh uses twice the reference radius coefficient. Its limiting input
is expressed in the reference coordinates on the same shell law. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Mesh
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 7200
set_option Elab.async false
attribute [local irreducible] Moving.System.run Shell.covariance Shell.fluctuation meshPotential
  Mesh.Quotient.Ordinary.continuousRun Dg Volume.fibreLoss RG.Shell.step

lemma center_range {ρ : Mollifier R3} {N : NoiseBasis ρ} {H ε b : ℝ}
    (hH : 1 ≤ H) (hr : H ≤ N.Kr) (he : 0 < ε) (hlo : ε/H ≤ b) (hhi : b ≤ H*ε) :
    N.lo*ε ≤ b ∧ b ≤ N.hi*ε := by
  have hp := zero_lt_one.trans_le hH
  have hl : N.lo ≤ 1/H :=
    (min_le_right ..).trans (div_le_div_of_nonneg_left zero_le_one hp (by linarith))
  have hu : H ≤ N.hi := by unfold NoiseBasis.hi; linarith
  refine ⟨(mul_le_mul_of_nonneg_right hl he.le).trans ?_,
    hhi.trans (mul_le_mul_of_nonneg_right hu he.le)⟩
  rwa [div_mul_eq_mul_div,one_mul]

theorem select {B : 𝓢(Shell.R4,ℝ)} {F : 𝓢(ℝ,ℝ)}
    (hpos : ∀ x, 0 ≤ B x) (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {D : DCutoff} {t : ℝ → ℝ} (hd : UV.Shape D t)
    (hcross : ∀ᶠ L : ℕ in atTop, ∀ ε ∈ Ioc (0:ℝ) (1/5), ∀ ht : 0 < t ε,
      ∃ γ, Shell.Gaussian (cross F (UV.bump D (t ε) ht) ε L) γ)
    {ρ : Mollifier R3} {M : NoiseBasis ρ} {μ : ℝ → ConformalQFT.Law} (hc : UV.Common D M μ) :
    ∃ (N : NoiseBasis ρ) (P : Plan N), Volume.Boosted P 81 ∧
    ∃ G > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
    let _ : NeZero P.L := ⟨P.odd.pos.ne'⟩
    let ν := UV.amplify (t ε) (μ ε)
    ∃ ht : 0 < t ε, let D' := UV.bump D (t ε) ht
    ∃ (A : D'.Dynamics P ε) (m₀ T : ℝ), A.Critical (D'.center P.L ε) m₀ ∧
    D'.IsLimit (dim ε) (D'.center P.L ε) m₀ P.L ν ∧ Estimates A T ∧ Narrow P D ε ∧
    ∃ (u : 𝓢(R3,ℝ)) (I J : A.S.rg.Shell) (m : ℝ) (x : ℕ → A.S.rg.Point) (v : A.S.rg.Point),
    (∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (Shell.profile F (power ε) ‖p‖ : ℂ)) ∧
    (∀ z, 1/128 ≤ ‖z‖ → u z = 0) ∧
    (∀ z : R3, 1 < ‖z‖ → DCutoff.eval A.J.D.C z = low F (power ε) z) ∧
    I.D.cov = continuumCov F (power ε) ∧ Links A I J ∧ 0 < fixed F P.L ε ∧
    Start A I (fixed F P.L ε) m x ∧ Tendsto (fun n => A.S.rg.size (x n-v)) atTop (𝓝 0) ∧
    ((∀ f : Test, HasCompactSupport f → ∀ V : Sm,
      (∀ z, DCutoff.eval V z = ∫ y, prefixLimit F u (power ε) y * f (z-y)) →
      ∀ᶠ r : ℕ in atTop, Tendsto (fun i => (Real.exp ((∫ z, f z * DCutoff.eval V z)/2):ℂ) *
        (Mesh.Quotient.Ordinary.continuousRun P.L ε I.D.cov I.M.P (A.S.rg.input v)
          (Volume.window r) f V i).1) atTop (𝓝 ((∫ φ, Real.exp (φ f) ∂ν : ℝ):ℂ))) →
      ∀ g ∈ Ioo 0 G, ∃ m, Critical ε g m ν) := by
  obtain ⟨K,hs,hK,hz,hr⟩ := Mesh.cardinal_exists
  obtain ⟨H,hH,κ₁,hκ₁,hmesh⟩ := critical_window hs hK hz hr hpos hB hF hn hd ρ
  obtain ⟨N,hKr,hunif,hconnect⟩ := common_basis hpos hB hF hn hd hcross ρ H
  obtain ⟨W,hW,hweighted⟩ := weighted_exists hB hF hn
  obtain ⟨κ₂,hκ₂,hplans⟩ := plans N hW
  let a := patch_cost hs hr hB hF hn
  let b := probe_limit hs hr hB hF hn
  let κ := min (min κ₁ κ₂) (min a.choose b.choose)
  have hk : 0 < κ := lt_min (lt_min hκ₁ hκ₂) (lt_min a.choose_spec.1 b.choose_spec.1)
  have hk₁ : κ ≤ κ₁ := (min_le_left ..).trans (min_le_left ..)
  have hk₂ : κ ≤ κ₂ := (min_le_left ..).trans (min_le_right ..)
  obtain ⟨c₁,hc₁,hm⟩ := hmesh κ ⟨hk,hk₁⟩
  obtain ⟨c₂,hc₂,hp⟩ := hplans κ ⟨hk,hk₂⟩
  obtain ⟨c₃,hc₃,he⟩ := uniform_estimates N hk
  let c := min (c₁/2) (min c₂ c₃)
  have hcp : 0 < c := lt_min (half_pos hc₁) (lt_min hc₂ hc₃)
  have hdouble : 2*c ≤ c₁ := by linarith only [show c ≤ c₁/2 from min_le_left ..]
  have hc₂' : c ≤ c₂ := (min_le_right ..).trans (min_le_left ..)
  have hc₃' : c ≤ c₃ := (min_le_right ..).trans (min_le_right ..)
  -- The common law supplies arbitrarily large odd lengths. Impose all
  -- three eventual conditions at its length before choosing ε.
  obtain ⟨L₀,hL⟩ := eventually_atTop.mp (hconnect.and
    ((hm (2*c) ⟨by positivity,hdouble⟩).and (he c ⟨hcp,hc₃'⟩)))
  let p (P : Plan N) := L₀ ≤ P.L ∧ P.κ = κ ∧ P.c = c ∧ W ≤ 1/4*P.cw ∧
    Wide P ∧ Volume.Boosted P 27 ∧ Volume.Boosted P 81
  have hav : ∀ᶠ L : ℕ in atTop, Odd L → ∃ P : Plan N, P.L = L ∧
      Volume.Boosted P 27 ∧ Volume.Boosted P 81 ∧ p P := by
    filter_upwards [eventually_ge_atTop L₀,hp c ⟨hcp,hc₂'⟩] with L hl hP ho
    obtain ⟨P,hPL,hkP,hcP,hw,hwid,h27,h81⟩ := hP ho
    exact ⟨P,hPL,h27,h81,hPL.symm ▸ hl,hkP,hcP,hw,hwid,h27,h81⟩
  obtain ⟨P,⟨hl,hkP,hcP,hw,hwid,h27,h81⟩,href⟩ := select_reference hd hc hunif hav
  obtain ⟨hcon,hwindow,hest⟩ := hL P.L hl
  have hbudget := hest P rfl hkP hcP hwid h27 h81
  rw [← hkP,← hcP] at hwindow
  obtain ⟨G,hG,hcrit⟩ := hwindow P.odd
  have hpatch : P.κ ∈ Ioc 0 a.choose :=
    ⟨P.κp,hkP.trans_le ((min_le_right ..).trans (min_le_left ..))⟩
  have hprobe : P.κ ∈ Ioc 0 b.choose :=
    ⟨P.κp,hkP.trans_le ((min_le_right ..).trans (min_le_right ..))⟩
  refine ⟨N,P,h81,G,hG,?_⟩
  filter_upwards [href,hcrit,hbudget,narrow P D,common_inputs hd hc]
    with ε hreal hmesh' hest' hnarrow hν inst ν
  obtain ⟨he',hlo,hhi,⟨ht,hnorm,hgap⟩,horbit,hcritical⟩ := hmesh'
  obtain ⟨A,m₀,hA,hlim,hroom⟩ := hreal ht
  obtain ⟨T,hT⟩ := hest' A hroom
  obtain ⟨I,J,hlink,hcov,hgauss⟩ := channels A (hcon ε he' ht)
  have hpow := power_interval he'
  obtain ⟨u,_,hsupp,_,hu⟩ := Shell.profile_shape hpos hB hF (s := power ε)
    ⟨by linarith only [hpow.1],by linarith only [hpow.2]⟩
  obtain ⟨w,hrep,hnorm',hreal'⟩ := hweighted _ hpow u hu hsupp
  obtain ⟨hlow,hhigh⟩ := center_range hH hKr he'.1 hlo hhi
  obtain ⟨hh,m,x,v,v',hstart,hinput,htend,hbox,hpos',happroach⟩ :=
    paired_orbit A hs hr hB hF hn hu hsupp hrep hreal' (hnorm'.trans hw)
      hpatch hprobe hwid I hcov hgauss hlow hhigh hgap horbit
  refine ⟨ht,A,m₀,T,hA,hlim,hT,hnarrow,u,I,J,m,x,v,hu,hsupp,
    external_covariance he' hn hu hsupp hnorm A,hcov,hlink,
    (mul_pos N.lo_pos he'.1).trans_le hlow,hstart,htend,?_⟩
  intro hscalar
  obtain ⟨hprob,hi,hng,hexp⟩ := hν
  let _ : IsProbabilityMeasure I.M.P := I.M.probability
  let _ : IsProbabilityMeasure ν := hprob
  rw [hcov,hinput] at hscalar
  exact hcritical hu hsupp hrep hgauss hh hbox hpos' happroach hi hng hexp hscalar

end
end ConformalQFT.Lattice.Bridge
