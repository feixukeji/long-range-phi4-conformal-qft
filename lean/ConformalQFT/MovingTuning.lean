import ConformalQFT.MovingLate

/-! A single interval of bare quartic couplings, chosen before the
epsilon threshold, with real tuned masses and a local slope estimate. -/
namespace ConformalQFT.Lattice.Moving
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical Mesh
open scoped ENNReal SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000
set_option Elab.async false

namespace System

def CriticalOrbit (w : System) (N g m : ℝ) :=
  w.Tuned g m ∧ (∀ m', w.Tuned g m' → m' = m) ∧
  (∀ k, ‖(w.run g m k).m‖ ≤ N*(w.stage g k).x^2) ∧
  ∀ᶠ k in atTop, (w.late k).Ball (1/4) (w.run g m k)

lemma mass_zero_bound {w : System} {N g m : ℝ} (h : w.CriticalOrbit N g m) : |m| ≤ N*g^2 := by
  simpa only [run,bare,Complex.norm_real,Real.norm_eq_abs,stage,reference,center] using h.2.2.1 0

theorem tune_all {w : System} {G N : ℝ} (hN : 0 < N)
    (hr : ∀ g ∈ Ioo 0 G, ∀ j, (w.stage g j).Range G)
    (ht : ∀ g ∈ Ioo 0 G, ∀ j, (w.stage g j).Estimates N (w.step j))
    (hsmall : ∀ g ∈ Ioo 0 G, ∀ j, (w.stage g j).e ≤ 1)
    (hx : ∀ g ∈ Ioo 0 G, Tendsto (reference w.F w.L w.ε g) atTop (𝓝 (fixed w.F w.L w.ε)))
    (he : ∀ g ∈ Ioo 0 G, Tendsto (weight w.F w.L w.ε g) atTop (𝓝 w.ε)) :
    ∃ μ : ℝ → ℝ, (∀ g ∈ Ioo 0 G, w.CriticalOrbit N g (μ g)) ∧
      (∀ g ∈ Ioo 0 G, ∀ᶠ p : ℝ × ℝ in 𝓝 (g,g), p.1 ≤ p.2 →
        |μ p.2 - μ p.1| ≤ (w.stage p.2 0).e^(1/2-ηB) * |p.2-p.1|) ∧
      (∀ g ∈ Ioo 0 G, ∀ᶠ g' in 𝓝[>] g, |μ g' - μ g| ≤ |g'-g|) ∧
       ∀ g ∈ Ioo 0 G, ∀ᶠ g' in 𝓝[<] g, |μ g' - μ g| ≤ |g'-g| := by
  choose! μ hm using fun g hg => exists_tuned (hr g hg) (ht g hg)
  have hl := fun g hg => local_slope hr ht (μ := μ) hm (g := g) hg
  have hq (g) (hg : g ∈ Ioo 0 G) : (w.stage g 0).e^(1/2-ηB) ≤ 1 :=
    Real.rpow_le_one (hr g hg 0).epos.le (hsmall g hg _) (by norm_num [ηB])
  refine ⟨μ,fun g hg => ⟨hm _ hg,fun _ => unique_tuned (hr g hg) (ht g hg) (hm _ hg),
    (hm g hg).mass_bound (hr g hg) (ht g hg) hN (hsmall g hg),
    (hm g hg).late_ball (hr g hg) (hx g hg) (he g hg)⟩,hl,?_,?_⟩
  · intro g hg
    have h : Tendsto (fun t : ℝ => (g,t)) (𝓝[>] g) (𝓝 (g,g)) :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).mono_left nhdsWithin_le_nhds
    filter_upwards [h.eventually (hl g hg),self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hg)] with y hy hgt hmem
    exact (hy (le_of_lt hgt)).trans (mul_le_of_le_one_left (abs_nonneg _) (hq y hmem))
  · intro g hg
    have h : Tendsto (fun t : ℝ => (t,g)) (𝓝[<] g) (𝓝 (g,g)) :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    filter_upwards [h.eventually (hl g hg),self_mem_nhdsWithin] with y hy hlt
    rw [abs_sub_comm,abs_sub_comm y]
    exact (hy (le_of_lt hlt)).trans (mul_le_of_le_one_left (abs_nonneg _) (hq _ hg))

end System

def actual {K F : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) {L : ℕ} (ho : Odd L) {ε : ℝ}
    (he : ε ∈ Ioc (0:ℝ) (1/5)) (κ c : ℝ) : System :=
  ⟨F,L,ho,ε,κ,c,noise hs hn (power_interval he) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L)⟩

theorem tuning {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hK : ∀ t, K (-t) = K t)
    (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hpos : ∀ x, 0 ≤ B x)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {D : DCutoff} {t : ℝ → ℝ} (hd : UV.Shape D t) (ρ : Mollifier R3) :
    ∃ H ≥ (1:ℝ), ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∃ c₀ > (0:ℝ), ∀ c ∈ Ioc 0 c₀,
    ∃ L₀ ≥ 180, ∀ L : ℕ, ∀ ho : Odd L, L₀ ≤ L →
    ∃ N > (0:ℝ), ∃ G₀ > (0:ℝ), ∀ G ∈ Ioc 0 G₀, ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∃ he : ε ∈ Ioc (0:ℝ) (1/5),
    let w := actual hs hn ho he κ c
    let b := fixed F L ε
    (L:ℝ)^ε ≤ 4/3 ∧ b ∈ Ioo 0 (G/2) ∧ ε/H ≤ b ∧ b ≤ H*ε ∧
    (∃ ht : 0 < t ε, UV.Normalized (UV.bump D (t ε) ht) (dim ε) ∧
      |b - (UV.bump D (t ε) ht).center L ε| ≤ 1/32 * ε^(3/2:ℝ)) ∧
    (∀ g ∈ Ioo 0 G, ∀ k, let s := w.stage g k
      s.Range G ∧ s.x/H ≤ s.e ∧ s.e ≤ H*s.x ∧ s.e ≤ 1 ∧ s.Estimates N (w.step k)) ∧
    ∃ μ : ℝ → ℝ, (∀ g ∈ Ioo 0 G, w.CriticalOrbit N g (μ g)) ∧
      (∀ g ∈ Ioo 0 G, ∀ᶠ p : ℝ × ℝ in 𝓝 (g,g), p.1 ≤ p.2 →
        |μ p.2 - μ p.1| ≤ (w.stage p.2 0).e^(1/2-ηB) * |p.2-p.1|) ∧
      (∀ g ∈ Ioo 0 G, ∀ᶠ g' in 𝓝[>] g, |μ g' - μ g| ≤ |g'-g|) ∧
       ∀ g ∈ Ioo 0 G, ∀ᶠ g' in 𝓝[<] g, |μ g' - μ g| ≤ |g'-g| := by
  obtain ⟨C,hC,hwindow⟩ := window hpos hB hF hn hd ρ
  let H := max 1 (4*C)
  have hH : 1 ≤ H := le_max_left ..
  have hH' := zero_lt_one.trans_le hH
  have h₄ : 4*C ≤ H := le_max_right ..
  have h₂ : 2*C ≤ H := by linarith
  obtain ⟨κ₀,hκ₀,hest⟩ := estimates hs hK hr hB hF hn hc hH
  refine ⟨H,hH,κ₀,hκ₀,?_⟩
  intro κ hk
  obtain ⟨c₀,hc₀,Hc⟩ := hest κ hk
  refine ⟨c₀,hc₀,?_⟩
  intro c hcc
  obtain ⟨L₀,hL₀,HL⟩ := Hc c hcc
  refine ⟨L₀,hL₀,?_⟩
  intro L ho hL
  have hl : 1 < (L:ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hlog := Real.log_pos hl
  obtain ⟨N,hN,G₁,hG₁,hu⟩ := HL L ho hL (Real.log L/C) (by positivity)
    (4*C*Real.log L) (by positivity)
  obtain ⟨G₂,hG₂,hw⟩ := hwindow L hl
  refine ⟨N,hN,min G₁ (min G₂ H⁻¹),by positivity,?_⟩
  intro G hG
  obtain ⟨hg,hg'⟩ := le_min_iff.mp hG.2
  obtain ⟨hg₂,hgH⟩ := le_min_iff.mp hg'
  have ht := (Real.continuousAt_const_rpow (b := (0:ℝ)) (zero_lt_one.trans hl).ne').tendsto
  rw [Real.rpow_zero] at ht
  filter_upwards [hw G ⟨hG.1,hg₂⟩,Ioc_mem_nhdsGT (show (0:ℝ)<1/5 by norm_num),
    (ht.mono_left nhdsWithin_le_nhds).eventually_le_const (by norm_num : (1:ℝ)<4/3)]
    with ε hdata he hLe
  obtain ⟨hlo,hhi,hag,hb,heq,hb',hcenter,hgall⟩ := hdata
  refine ⟨he,?_⟩
  intro w b
  have hbp : b ∈ Ioo 0 G := ⟨hb.1,hb.2.trans (half_lt_self hG.1)⟩
  have ha : 0 < drift F L ε := (div_pos hlog hC).trans_le hlo
  have hε : 0 < ε := he.1
  have hsteps (g) (hgg : g ∈ Ioo 0 G) (k) :
      let s := w.stage g k
      s.Range G ∧ s.x/H ≤ s.e ∧ s.e ≤ H*s.x ∧ s.e ≤ 1 ∧ s.Estimates N (w.step k) := by
    intro s
    obtain ⟨hx,he₁,he₂⟩ := (hgall g hgg).2.2 k
    have hlo' : s.x/H ≤ s.e := (div_le_div_of_nonneg_left hx.1.le (by positivity) h₂).trans he₁
    have hhi' : s.e ≤ H*s.x := he₂.trans (mul_le_mul_of_nonneg_right h₄ hx.1.le)
    have hsmall : s.e ≤ 1 := hhi'.trans (by
      rw [← le_div_iff₀' hH',one_div]
      exact hx.2.le.trans hgH)
    exact ⟨⟨hL₀.trans hL,he,hcc.1,(div_pos hx.1 hH').trans_le hlo',ha,hbp,hag,hx⟩,hlo',hhi',
      hsmall,hu G ⟨hG.1,hg⟩ he hLe ⟨hlo,hhi⟩ hbp hag heq k _ hx _ ⟨hlo',hhi'⟩⟩
  refine ⟨hLe,hb,(div_le_div_of_nonneg_left hε.le (by positivity) h₄).trans hb'.1,
    hb'.2.trans (mul_le_mul_of_nonneg_right h₂ hε.le),hcenter,hsteps,?_⟩
  exact System.tune_all hN (fun g hg k => (hsteps g hg k).1)
    (fun g hg k => (hsteps g hg k).2.2.2.2) (fun g hg k => (hsteps g hg k).2.2.2.1)
    (fun g hg => (hgall g hg).1) (fun g hg => (hgall g hg).2.1)

end
end ConformalQFT.Lattice.Moving
