import ConformalQFT.TwistGainSum

/-!
# A single marked polymer on the twisted quotient (§4.6)

The constant projection is taken on the fine lattice. On its support the
product of the restored tilde weights is the grouped central-block weight.
Only a singleton needs a gain from field scaling. All larger connected
sets gain from the difference in the two cardinality weights.
-/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
attribute [local irreducible] System.run Shell.covariance meshPotential

namespace Gain

lemma large_scales {κ c : ℝ} (hk : 0 < κ) (hc : 0 < c) :
    ∀ᶠ L : ℕ in atTop, 180 ≤ L ∧ 8*(16:ℝ)^9 ≤ (L:ℝ)^5 ∧
      ∀ ε ∈ Ioc (0:ℝ) (1/5), 4*(L:ℝ)^(1-2*scalingDimension ε) ≤ 1/2 ∧
        2*(L:ℝ)^(-scalingDimension ε) ≤ 1 ∧
        (L:ℝ)^(-scalingDimension ε)*(5+fee hk/c) ≤ 1/256 := by
  have ht : Tendsto (fun L : ℕ => (L:ℝ)^(-(1/4):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  have hu := ht.mul_const (5+fee hk/c)
  rw [zero_mul] at hu
  filter_upwards [eventually_ge_atTop 180,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (8*(16:ℝ)^9),
    ht.eventually_le_const (by norm_num : (0:ℝ) < 1/8),
    hu.eventually_le_const (by norm_num : (0:ℝ) < 1/256)] with L hl hb hs h
  have hp : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  refine ⟨hl,hb.trans (le_self_pow₀ hp (by decide)),fun ε he => ?_⟩
  have hd : 7/10 ≤ scalingDimension ε := by unfold scalingDimension; linarith [he.2]
  have h₁ := (Real.rpow_le_rpow_of_exponent_le hp
    (show 1-2*scalingDimension ε ≤ -(1/4) by linarith)).trans hs
  have h₂ := Real.rpow_le_rpow_of_exponent_le hp
    (show -scalingDimension ε ≤ -(1/4) by linarith)
  have hf := fee_pos hk
  exact ⟨by linarith only [h₁],by linarith only [h₂,hs],
    (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans h⟩

lemma weak_coupling {A : ℝ} (hA : 1 ≤ A) {L : ℕ} (ho : Odd L) :
    ∃ G₀ > (0:ℝ), ∀ x ∈ Ioc 0 G₀,
      x ≤ 1 ∧ x*(amp L)^4 ≤ couplingCap hA ∧ x*(6*A^2 + A) ≤ 1/2048 := by
  have h := couplingCap_pos hA
  have hp : 0 < amp L := by unfold amp; have := ho.pos; positivity
  have ha := zero_lt_one.trans_le hA
  refine ⟨min 1 (min (couplingCap hA / (amp L)^4) ((1/2048)/(6*A^2+A))),
    by positivity,fun x hx => ?_⟩
  obtain ⟨h1,h2⟩ := le_min_iff.mp hx.2
  obtain ⟨h3,h4⟩ := le_min_iff.mp h2
  exact ⟨h1,(le_div_iff₀ (by positivity)).mp h3,(le_div_iff₀ (by positivity)).mp h4⟩

end Gain

theorem principal_gain {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) {A : ℝ} (hA : 1 ≤ A) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∃ c₀ > (0:ℝ), ∀ c ∈ Ioc 0 c₀,
    ∀ᶠ L : ℕ in atTop, ∀ ho : Odd L, ∃ G₀ > (0:ℝ), ∀ x ∈ Ioc 0 G₀,
    ∀ ε : ℝ, ∀ he : ε ∈ Ioc (0:ℝ) (1/5), (L:ℝ)^ε ≤ 4/3 →
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    ∀ (g m : ℝ) (k : ℕ), let u := S.run g m k
    x/2 ≤ u.g.re → ‖u.g‖ ≤ 2*x → ‖u.m‖ ≤ x → |C S (k+1) 0| ≤ A →
    ∀ {a : ℕ} [NeZero a] (ha : Odd a), 29 ≤ a → ∀ W : Volume.Activities (a*S.L),
    Volume.Local W → Volume.Supported W → Volume.At 0 W →
    ∀ b ≥ (0:ℝ), JetMass L (activityRadius c x) (2*κ) W b →
    ‖projectValue hs S k ha W‖ ≤ b ∧
    JetMass L (2*activityRadius c x) κ
      (principal hs S g m k ha W - projectValue hs S k ha W • principalUnit S g m k a) (b/8) := by
  have hreg := mesh_regulator hs hr hB hF hn (by decide : 2 ≤ 6) (by decide)
  refine ⟨hreg.choose/108,div_pos hreg.choose_spec.1 (by norm_num),fun κ hk =>
    ⟨Gain.radiusCap hA/2,half_pos (Gain.radiusCap_pos hA),fun c hc => ?_⟩⟩
  filter_upwards [Gain.large_scales hk.1 hc.1] with L hL ho
  obtain ⟨hl,hgap,hscale⟩ := hL
  obtain ⟨G₀,hG₀,hsmall⟩ := Gain.weak_coupling hA ho
  refine ⟨G₀,hG₀,?_⟩
  intro x hx ε he hpow S inst g m k u hgr hg hm hcov a _ ha hsize W hw hsupp h0 b _ hb
  obtain ⟨h₁,h₂,h₃⟩ := hsmall x hx
  obtain ⟨hdown,hdir,hgain⟩ := hscale ε he
  have P : Gain.Params hA S x g m k :=
    ⟨he,hpow,hk.1,hc,⟨hx.1,h₁⟩,h₂,h₃,hgr,hg,hm,hcov⟩
  obtain ⟨w,hpos,hsum,hjet⟩ := hb
  refine Gain.total P hs ha hl hgap hdown hdir hgain hsupp h0 hpos hsum fun Y => ?_
  let _ : NeZero L := ⟨ho.pos.ne'⟩
  exact Gain.avg_box hs hr hB hF hn he ha ho (by omega) (by omega) k hk hw (hpos Y) (hjet Y)

end
end ConformalQFT.Lattice.Mesh.Quotient
