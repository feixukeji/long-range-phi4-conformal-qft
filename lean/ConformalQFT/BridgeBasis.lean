import ConformalQFT.BridgeData
import ConformalPhi4.UV.Autonomous

/-! A single covariance bound for the lattice limit, the reference
decomposition and the shell connecting them. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Shell Mesh DCutoff
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6600
set_option Elab.async false

def Connecting (F : ℝ → ℝ) (D : DCutoff) (ε : ℝ) (L : ℕ) (K : ℝ) :=
  ∃ (X Y : CovarianceData K 6 L ε) (M : FluctuationLaw X) (_ : FluctuationLaw Y),
    X.cov = continuumCov F (power ε) ∧ Gaussian (Band.band F (power ε) L) M.P ∧
    Y.cov.C = X.cov.C ∧ Y.cov.Cp = D.P (dim ε) 0 1 ∘ euclid

variable {F : 𝓢(ℝ,ℝ)} {D : DCutoff} {ε : ℝ} {t : ℝ → ℝ}
    {ρ : Mollifier R3} {N : NoiseBasis ρ} {L : ℕ}

lemma enlarge_uniform (hu : D.Uniform N) {K R : ℝ} (hk : N.K₁ ≤ K) (hr : N.Kr ≤ R) :
    D.Uniform ({N with K₁ := K, Kr := R, kp := N.kp.trans_le hk, krp := N.krp.trans_le hr} :
      NoiseBasis ρ) := by
  constructor
  · intro l hl e he
    obtain ⟨X,h₁,h₂,h₃,⟨M⟩⟩ := hu.data l hl e he
    exact ⟨X.inflate hk,h₁,h₂,h₃,⟨⟨M.P,M.probability,M.gaussian,M.centered,M.covariance⟩⟩⟩
  intro l e hl he he' hel
  have h := hu.ref l e hl he he' hel
  exact ⟨(div_le_div_of_nonneg_left (Real.log_nonneg hl) N.krp hr).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right hr (Real.log_nonneg hl))⟩

lemma connect {K H T : ℝ} (hK : 0 < K) (hH : 0 < H) (hL : 1 < L)
    (he : ε ∈ Ioc (0:ℝ) (1/5)) (ht : 0 < t ε) (ht' : t ε ≤ T)
    (hd : UV.Normalized (UV.bump D (t ε) ht) (dim ε))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) {u : 𝓢(R3,ℝ)}
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (profile F (power ε) ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0)
    (X : CovarianceData K 6 L ε) (M : FluctuationLaw X)
    (hx : X.cov = continuumCov F (power ε)) (hp : Gaussian (Band.band F (power ε) L) M.P)
    (Y : CovarianceData H 6 L ε)
    (hy : (Y.C:E3 → ℝ) = fun x => (UV.bump D (t ε) ht).P (dim ε) 0 1 (euclid x))
    (hy' : Y.Cp = Y.C)
    (hpos : ∃ γ, Gaussian (cross F (UV.bump D (t ε) ht) ε L) γ) :
    Connecting F (UV.bump D (t ε) ht) ε L (K+H+total (cost F D T)) := by
  have hc : (X.C:E3 → ℝ) = low F (power ε) ∘ euclid := congrArg Cov.C hx
  obtain ⟨γ,hγ⟩ := hpos
  obtain ⟨hoff,hb⟩ := difference hn he hu hz ht ht' hd hc hy
  have hΓ (x : E3) : (Y.Γ + (X.C-Y.C) : Sm).val x = cross F (UV.bump D (t ε) ht) ε L (euclid x) := by
    have hy₀ := Y.covariance_split x
    rw [hy'] at hy₀
    simp only [hy,map_smul] at hy₀
    change (Y.Γ:E3 → ℝ) x + ((X.C:E3 → ℝ) x - (Y.C:E3 → ℝ) x) = _
    rw [hc,hy,cross,show -(2*dim ε) = -(3-ε)/2 by unfold dim; ring]
    simp only [Function.comp_apply] at hy₀ ⊢
    linarith only [hy₀]
  have hw (a) := (cost_pos F D T a).le
  obtain ⟨Z,hZ,hZ',_,M',_⟩ := join hL he hK hH X Y hy' hw hoff hb hγ hΓ
  have hle : K ≤ K+H+total (cost F D T) := by linarith [(hw 0).trans (parts hw).2.2.2]
  refine ⟨X.inflate hle,Z,⟨M.P,M.probability,M.gaussian,M.centered,M.covariance⟩,M',hx,hp,?_,?_⟩
  · exact congrArg Subtype.val hZ
  exact (congrArg Subtype.val hZ').trans hy

theorem common_basis {B : 𝓢(Shell.R4,ℝ)} (hpos : ∀ x, 0 ≤ B x)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) (hd : UV.Shape D t)
    (hcross : ∀ᶠ L : ℕ in atTop, ∀ ε ∈ Ioc (0:ℝ) (1/5), ∀ ht : 0 < t ε,
      ∃ γ, Gaussian (cross F (UV.bump D (t ε) ht) ε L) γ) (ρ : Mollifier R3) (H : ℝ) :
    ∃ N : NoiseBasis ρ, H ≤ N.Kr ∧
      (∀ ε ∈ Ioc (0:ℝ) (1/5), ∀ ht : 0 < t ε, (UV.bump D (t ε) ht).Uniform N) ∧
      ∀ᶠ L : ℕ in atTop, ∀ ε ∈ Ioc (0:ℝ) (1/5), ∀ ht : 0 < t ε,
        Connecting F (UV.bump D (t ε) ht) ε L N.K₁ := by
  obtain ⟨N,hN⟩ := hd.matched ρ
  obtain ⟨_,_,T,hT⟩ := hd.amplitude
  obtain ⟨K,hK,hk⟩ := Band.covariance_data F 6
  let J := K+N.K₁+total (cost F D T)
  have hnn := (cost_pos F D T 0).le.trans (parts (fun a => (cost_pos F D T a).le)).2.2.2
  have hj : N.K₁ ≤ J := by unfold J; linarith
  let R := max H N.Kr
  have hr : N.Kr ≤ R := le_max_right ..
  refine ⟨{N with K₁ := J, Kr := R, kp := N.kp.trans_le hj, krp := N.krp.trans_le hr},
    le_max_left ..,fun ε he ht => enlarge_uniform (hN.2 ε he ht) hj hr,?_⟩
  filter_upwards [hcross,eventually_gt_atTop 1] with L hL hl ε he ht
  have he' := power_interval he
  obtain ⟨u,_,hz,_,hu⟩ := profile_shape hpos hB hF (s := power ε)
    ⟨by linarith [he'.1],by linarith [he'.2]⟩
  obtain ⟨X,hx,_,M,hp⟩ := hk ε he u hu hz L (by exact_mod_cast hl.le)
  obtain ⟨Y,_,hy,hy',_⟩ := (hN.2 ε he ht).data L hl.le ε ⟨he.1.le,he.2⟩
  obtain ⟨hrange,_,hnorm⟩ := hT ε he
  exact connect hK N.kp hl he ht hrange.2 hnorm hn hu hz X M hx hp Y hy hy' (hL ε he ht)

end
end ConformalQFT.Lattice.Bridge
