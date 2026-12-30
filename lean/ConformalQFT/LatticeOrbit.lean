import ConformalQFT.MovingEquilibrium
import ConformalQFT.MeshCardinal
import ConformalQFT.ShellBump

/-! A common choice of the lattice interpolation and shell profile,
with a bare interval chosen before epsilon. -/
namespace ConformalQFT.Lattice.Moving
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Mesh
open scoped ENNReal SchwartzMap FourierTransform Real
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option Elab.async false

theorem lattice_orbit {D : DCutoff} {t : ℝ → ℝ} (hd : UV.Shape D t) (ρ : Mollifier R3) :
    ∃ (K : 𝓢(ℝ,ℝ)) (B : 𝓢(Shell.R4,ℝ)) (F : 𝓢(ℝ,ℝ)),
    ∃ hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0,
    ∃ hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1,
    (∀ t, K (-t) = K t) ∧ (∀ z : ℤ, K z = if z = 0 then 1 else 0) ∧
    (∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n)) ∧
    (∀ x, 0 ≤ B x) ∧ (∀ x, 1/256 ≤ ‖x‖ → B x = 0) ∧
    (∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ)) ∧
    ∃ H ≥ (1:ℝ), ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∃ c₀ > (0:ℝ), ∀ c ∈ Ioc 0 c₀,
    ∀ᶠ L : ℕ in atTop, 180 ≤ L ∧ ∀ ho : Odd L,
    ∃ N > (0:ℝ), ∃ G₀ > (0:ℝ), ∀ G ∈ Ioc 0 G₀, ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∃ he : ε ∈ Ioc (0:ℝ) (1/5),
    let S := actual hs hn ho he κ c
    let b := fixed F L ε
    (L:ℝ)^ε ≤ 4/3 ∧ b ∈ Ioo 0 (G/2) ∧ ε/H ≤ b ∧ b ≤ H*ε ∧
    (∃ ht : 0 < t ε, UV.Normalized (UV.bump D (t ε) ht) (dim ε) ∧
      |b - (UV.bump D (t ε) ht).center L ε| ≤ 1/32 * ε^(3/2:ℝ)) ∧
    (∀ g ∈ Ioo 0 G, ∀ k, let s := S.stage g k
      s.Range G ∧ s.x/H ≤ s.e ∧ s.e ≤ H*s.x ∧ s.e ≤ 1 ∧ s.Estimates N (S.step k)) ∧
    1 ≤ (S.late 0).h ∧ S.Equilibrium ∧
    ∃ μ : ℝ → ℝ, (∀ g ∈ Ioo 0 G, S.CriticalOrbit N g (μ g)) ∧
      ∀ g ∈ Ioo 0 G, ∀ᶠ p : ℝ × ℝ in 𝓝 (g,g), p.1 ≤ p.2 →
        |μ p.2 - μ p.1| ≤ (S.stage p.2 0).e^(1/2-ηB) * |p.2-p.1| := by
  obtain ⟨K,hs,hK,hc,hr⟩ := cardinal_exists
  obtain ⟨B,F,hpos,_,hB,hF,_,_,hn⟩ := Shell.profile_exists
  obtain ⟨H,hH,a,ha,ha'⟩ := tuning hs hK hc hr hpos hB hF hn hd ρ
  obtain ⟨a',h₁,h₂⟩ := equilibrium hs hr hpos hB hF hn hH
  refine ⟨K,B,F,hs,hn,hK,hc,hr,hpos,hB,hF,H,hH,min a a',lt_min ha h₁,?_⟩
  intro κ hk
  obtain ⟨b,hb,hb'⟩ := ha' κ ⟨hk.1,hk.2.trans (min_le_left ..)⟩
  obtain ⟨b',h₃,h₄⟩ := h₂ κ ⟨hk.1,hk.2.trans (min_le_right ..)⟩
  refine ⟨min b b',lt_min hb h₃,?_⟩
  intro c hc'
  obtain ⟨L₀,hl,hL⟩ := hb' c ⟨hc'.1,hc'.2.trans (min_le_left ..)⟩
  filter_upwards [eventually_ge_atTop L₀,h₄ c ⟨hc'.1,hc'.2.trans (min_le_right ..)⟩]
    with L hL' h₅
  refine ⟨hl.trans hL',fun ho => ?_⟩
  obtain ⟨N,hN,G₀,hG₀,hG⟩ := hL L ho hL'
  refine ⟨N,hN,G₀,hG₀,fun G h => ?_⟩
  filter_upwards [hG G h,h₅ ho] with ε hε h₆
  obtain ⟨he,hq,hu,hlo,hhi,hmatch,hst,μ,hm,hμ,_⟩ := hε
  obtain ⟨g,hg⟩ := exists_between h.1
  obtain ⟨hh,heq⟩ := h₆ he hq hlo hhi (hm g hg)
  exact ⟨he,hq,hu,hlo,hhi,hmatch,hst,hh,heq,μ,hm,hμ⟩

end
end ConformalQFT.Lattice.Moving
