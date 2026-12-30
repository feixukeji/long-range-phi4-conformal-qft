import ConformalQFT.BridgeOrbit

/-! Use the same fluctuation law and covariance kernels for the
autonomous lattice limit and for its expression in reference coordinates. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Mesh Moving
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
set_option Elab.async false
attribute [local irreducible] Dg Volume.fibreLoss System.run Shell.covariance meshPotential
  concreteStep RG.Shell.step

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
    (A : D.Dynamics P ε)

def channel (X : CovarianceData N.K₁ 6 P.L ε) (M : FluctuationLaw X) : A.S.rg.Shell := by
  have h := P.est ε ⟨A.small.pos,A.S.small.bms⟩ _ A.S.range X M
  let r := h.1.vBound.choose
  exact ⟨X,M,r,h.1.vBound.choose_spec.1,h.1.vBound.choose_spec.2.trans P.vbound,h.2.1⟩

def Links (I J : A.S.rg.Shell) :=
  I.D.Cp = I.D.C ∧ J.D.C = I.D.C ∧ J.D.Cp = A.J.D.C

lemma channels {F : 𝓢(ℝ,ℝ)} (h : Connecting F D ε P.L N.K₁) :
    ∃ I J : A.S.rg.Shell, Links A I J ∧ I.D.cov = continuumCov F (power ε) ∧
      Shell.Gaussian (Band.band F (power ε) P.L) I.M.P := by
  obtain ⟨X,Y,M,M',hx,hp,h₁,h₂⟩ := h
  refine ⟨channel A X M,channel A Y M',⟨?_,Subtype.ext h₁,?_⟩,hx,hp⟩
  · apply Subtype.ext
    change X.cov.Cp = X.cov.C
    rw [hx]; rfl
  · apply Subtype.ext
    change Y.cov.Cp = (A.J.D.C:E3 → ℝ)
    rw [h₂,A.wick]; rfl

lemma large_radius {b : ℝ} (hb : 0 < b) (hhi : b ≤ N.hi*ε) :
    1 ≤ (enlarged A hb).h := by
  have hh := A.S.small.h30
  have hp := P.cp
  change 1 ≤ 2*P.c*b^(-(1/4):ℝ)
  rw [Real.rpow_neg hb.le,← div_eq_mul_inv,one_le_div (Real.rpow_pos_of_pos hb _)]
  exact (Real.rpow_le_rpow hb.le hhi (by norm_num : (0:ℝ) ≤ 1/4)).trans (by linarith)

def Start (I : A.S.rg.Shell) (b m : ℝ) (x : ℕ → A.S.rg.Point) :=
  x 0 = A.start b m ∧ Trajectory A I x ∧
  ∀ k, |(x k).1| ≤ 1/8*A.S.rg.a ∧ |(x k).2.1| ≤ P.C*ε^2

theorem paired_orbit {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {u : 𝓢(R3,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (Shell.profile F (power ε) ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0)
    {w : WeightedKernels} (hw : RepresentsKernel F (power ε) u w)
    (hwr : RealKernelData w.data) (hwn : w.kernelNorm ≤ 1/4*P.cw)
    (hk : P.κ ∈ Ioc 0 (patch_cost hs hr hB hF hn).choose)
    (hk' : P.κ ∈ Ioc 0 (probe_limit hs hr hB hF hn).choose)
    (hwide : Wide P) (I : A.S.rg.Shell) (hd : I.D.cov = continuumCov F (power ε))
    (hp : Shell.Gaussian (Band.band F (power ε) P.L) I.M.P)
    (hlo : N.lo*ε ≤ fixed F P.L ε) (hhi : fixed F P.L ε ≤ N.hi*ε)
    (hgap : |fixed F P.L ε-A.S.rg.gbar| ≤ 1/32*A.S.rg.a) :
    let S := actual hs hn P.odd A.S.small.range P.κ (2*P.c)
    (∃ R g m, S.CriticalOrbit R g m) →
    1 ≤ (S.late 0).h ∧
    ∃ (m : ℝ) (x : ℕ → A.S.rg.Point) (v : A.S.rg.Point) (v' : Bulk),
      Start A I (fixed F P.L ε) m x ∧ A.S.rg.input v = v'.input w ∧
      Tendsto (fun n => A.S.rg.size (x n-v)) atTop (𝓝 0) ∧
      v'.InRange (S.late 0) ∧ 0 < v'.g.re ∧
      ∀ R g m, S.CriticalOrbit R g m → Approaches atTop (S.run g m) v' := by
  rintro S ⟨R,g,m,hcrit⟩
  let b := fixed F P.L ε
  have hb : 0 < b := (mul_pos N.lo_pos A.small.pos).trans_le hlo
  let s := enlarged A hb
  have hbb : b ∈ Ioc 0 (P.A*ε) :=
    ⟨hb,hhi.trans (mul_le_mul_of_nonneg_right P.cover A.small.pos.le)⟩
  have hest := hwide ε ⟨A.small.pos,A.S.small.bms⟩ b hbb I.D I.M
  let J : s.Shell := ⟨I.D,I.M,I.v,I.hv,I.vn,hest.2⟩
  have hf : s.q-1 = s.q^2*J.av*b := autonomous_coefficient (s := s) J hd rfl
  have hbudget := new_budget A hb hlo hhi J hf
  have hh := large_radius A hb hhi
  have hS : S.late 0 = endStage s F := rfl
  obtain ⟨v,hv,⟨z,hz',hzin⟩,heq,hlim⟩ :=
    common_limit (s := s) hs hr hB hF hn hu hz A.S.small.range P.L1 hw hk hk'
      J hd hp rfl hh hwr hwn hbudget A.small hcrit
  have hfix : J.flow.f z = z := by
    apply Moving.input_injective
    have ha := s.input_adm hbudget.box (hz'.trans (by norm_num))
    rw [J.flow_eq ha]
    rw [← hzin] at heq
    exact heq
  obtain ⟨μ,x,y,hx,hpath,hb',hy,hclose⟩ := start_orbit A hb hgap J I rfl rfl rfl
    hbudget z hz' hfix
  have hg : 0 < v.g.re := Bulk.positive hv (by
    change 1/4*s.a < s.gbar
    linarith [hbudget.box.quartic,s.gp])
  exact ⟨hh,μ,x,y,v,⟨hx,hpath,hb'⟩,hy.trans hzin,hclose,hS.symm ▸ hv,hg,hlim⟩

end
end ConformalQFT.Lattice.Bridge
