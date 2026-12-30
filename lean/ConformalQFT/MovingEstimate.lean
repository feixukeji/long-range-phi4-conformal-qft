import ConformalQFT.MeshUniform
import ConformalQFT.MeshDrift
import ConformalQFT.MovingBox
import ConformalQFT.MovingMass
import ConformalQFT.MovingRem
import ConformalQFT.MovingQuartic

/-! The moving box estimate. The comparison between the current center
and its weight is fixed before choosing the blocking factor. After that
choice the upper bound for the bare coupling is independent of ε. -/
namespace ConformalQFT.Lattice.Moving
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical Mesh
open scoped ENNReal SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option Elab.async false
attribute [local irreducible] BMS.Order.Readout.count BMS.Order.Stability.rcount Dg QEstimate.count

namespace Stage

abbrev a (s : Stage) := drift s.F s.L s.ε
abbrev b (s : Stage) := fixed s.F s.L s.ε
abbrev r (s : Stage) := rate s.a s.b s.x
abbrev next (s : Stage) := s.follow s.r
abbrev slope (s : Stage) := 1+s.a*s.b-2*s.a*s.x
abbrev gain (s : Stage) := factor s.a s.b s.x
abbrev rateM (s : Stage) := (s.L:ℝ)^((3+s.ε)/2)
abbrev multiplier (s : Stage) := s.rateM / s.r^(2-ηB)
abbrev loss (s : Stage) := (1-s.gain)/128 + spacing s.L s.k / 128

def quarticError (s : Stage) (u v : State) :=
  v.g - (s.next.x:ℂ) - (s.slope:ℂ)*(u.g - (s.x:ℂ))
def massError (s : Stage) (u v : State) := v.m - (s.rateM:ℂ)*u.m

/-- Conclusions for the transformation on the complex box. -/
def Estimates (s : Stage) (N : ℝ) (T : State → State) :=
  (∀ u, s.Ball 2 u →
    s.next.Regular (T u) ∧ s.next.RBall (1/64) (T u).R ∧
    ‖s.quarticError u (T u)‖ ≤ s.loss*s.next.q ∧
    ‖s.massError u (T u)‖ ≤ N*s.x^2 ∧
    ‖s.massError u (T u)‖ ≤ 1/64*s.next.m ∧
    (u.IsReal s.L 0 → (T u).IsReal s.L 0)) ∧
  ∀ u v : State, ∀ {U : Set ℂ}, IsOpen U → (∀ z ∈ U, s.Ball 2 (u.line v z)) →
    OnLine 10 s.L U (fun z => T (u.line v z))

end Stage

private lemma large_block {D : ℝ} (hD : 0 < D) :
    ∃ l : ℕ, ∀ L : ℕ, l ≤ L → 1 ≤ L →
    ∀ ε ∈ Ioc (0:ℝ) (1/5), D*(L:ℝ)^(-(1-ε)/2) ≤ 1/65536 := by
  have h := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul D
  rw [mul_zero] at h
  obtain ⟨l,hl⟩ := eventually_atTop.1 (h.eventually_le_const
    (by norm_num : (0:ℝ) < 1/65536))
  refine ⟨l,fun L hL hl' ε he => le_trans ?_ (hl L hL)⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hl' : (1:ℝ) ≤ L) (by linarith [he.2])) hD.le

private lemma quartic_width {H : ℝ} (hH : 1 ≤ H) :
    ∃ b₀ > (0:ℝ), ∀ x ∈ Ioc 0 b₀, ∀ e : ℝ, 0 < e → e ≤ H*x → 2*e^(3/2:ℝ) ≤ x/2 := by
  obtain ⟨b₀,hb₀,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (eventually_power_le
    (2*H^(3/2:ℝ)) (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ) < 3/2))
  refine ⟨b₀,hb₀,fun x hx e he hhi => ?_⟩
  have h' : 2*H^(3/2:ℝ)*x^(3/2:ℝ) ≤ 1/2*x^(1:ℝ) := h hx
  rw [Real.rpow_one,show (1:ℝ)/2*x = x/2 by ring, mul_assoc,
    ← Real.mul_rpow (zero_le_one.trans hH) hx.1.le] at h'
  exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow he.le hhi (by norm_num))
    zero_le_two) h'

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hK : ∀ t, K (-t) = K t)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)

include hK hr hB hF in
theorem estimates (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0) {H : ℝ} (hH : 1 ≤ H) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∃ c₀ > (0:ℝ), ∀ c ∈ Ioc 0 c₀,
    ∃ L₀ ≥ 180, ∀ L : ℕ, ∀ ho : Odd L, L₀ ≤ L →
    ∀ a₀ > (0:ℝ), ∀ a₁ > (0:ℝ), ∃ N > (0:ℝ), ∃ G₀ > (0:ℝ),
    ∀ G ∈ Ioc 0 G₀, ∀ {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)), (L:ℝ)^ε ≤ 4/3 →
    let a := drift F L ε
    let b := fixed F L ε
    a ∈ Icc a₀ a₁ → b ∈ Ioo 0 G → a*G ≤ 1/4 → 1+a*b = (L:ℝ)^ε →
    ∀ k : ℕ, ∀ x ∈ Ioo 0 G, ∀ e ∈ Icc (x/H) (H*x),
    let s : Stage := ⟨F,L,ε,κ,c,k,x,e⟩
    let P := noise hs hn (power_interval he) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    s.Estimates N (advance F (power ε) ho k P) := by
  obtain ⟨J,hJ,hker⟩ := uniform_control hB hF hn
  let A := max J (2*H^3)
  have hA : 0 < A := hJ.trans_le (le_max_left ..)
  obtain ⟨κ₁,hκ₁,HS⟩ := step_uniform (hσ := (by decide : 2 ≤ 6)) hs hK hr hB hF hn hc
    (by decide : 9 ≤ 10) (by decide) (by decide) hA
  obtain ⟨κ₂,hκ₂,HD⟩ := Contour.drift_gap (hσ := (by decide : 2 ≤ 6)) hs hr hB hF hn
    (by decide : 9 ≤ 10) (by decide) (by decide) hA
  refine ⟨min κ₁ κ₂,lt_min hκ₁ hκ₂,?_⟩
  intro κ hk
  obtain ⟨hk₁,hk₂⟩ := le_min_iff.mp hk.2
  obtain ⟨c₀,hc₀,HS'⟩ := HS κ ⟨hk.1,hk₁⟩
  refine ⟨c₀,hc₀,?_⟩
  intro c hcc
  obtain ⟨D,hD,l,hl,Hstep⟩ := HS' c hcc.1
  obtain ⟨l',hq⟩ := large_block hD
  refine ⟨max l l',hl.trans (le_max_left ..),?_⟩
  intro L ho hL a₀ ha₀ a₁ ha₁
  obtain ⟨hl₁,hl₂⟩ := max_le_iff.mp hL
  obtain ⟨C,hC,d₁,hd₁,HS''⟩ := Hstep L ho hl₁
  obtain ⟨N,hN,d₂,hd₂,HD'⟩ := HD κ ⟨hk.1,hk₂⟩ c hcc.1 L ho (by omega)
  obtain ⟨d₃,hd₃,hw⟩ := quartic_width hH
  obtain ⟨d₄,hd₄,hR⟩ := rem_budget hH hC
  obtain ⟨d₅,hd₅,hg⟩ := quartic_budget hH hN ha₀ ha₁
  obtain ⟨d₆,hd₆,hm⟩ := mass_budget hH hN
  refine ⟨N,hN,min (min (min d₁ d₂) (min d₃ d₄)) (min (min d₅ d₆) 1),by positivity,?_⟩
  intro G hG ε he hLe a b ha hb hag heq k x hx e hE s P
  have hx' := hx.2.le.trans hG.2
  simp only [le_min_iff] at hx'
  obtain ⟨⟨⟨hx₁,hx₂⟩,hx₃,hx₄⟩,⟨hx₅,hx₆⟩,hx₀⟩ := hx'
  have hep : 0 < e := (div_pos hx.1 (zero_lt_one.trans_le hH)).trans_le hE.1
  have hℓ : 1 ≤ (L:ℝ) := by exact_mod_cast ho.pos
  have hq₀ : 0 ≤ D*(L:ℝ)^(-(1-ε)/2) := by positivity
  have hspace : spacing L k ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold spacing; positivity,inv_le_one_of_one_le₀ (one_le_pow₀ hℓ)⟩
  have hker' : KernelBound (L^k) A s.kernel :=
    Contour.kernel_mono (hker _ (power_interval he) L ho.pos k).2.1 (le_max_left ..)
  have hbox {u} (hu : s.Ball 2 u) := Stage.ball_in_box (s := s) hH (le_max_right _ _)
    ⟨hx.1,hx₀⟩ hep hE.2 (hw x ⟨hx.1,hx₃⟩ e hep hE.2) hker' hu
  have hrat := rate_bounds (ha₀.trans_le ha.1) hb hag hx
  have hrp : 0 < s.r := (by norm_num : (0:ℝ) < 3/4).trans_le hrat.1
  obtain ⟨hmain,hline⟩ := HS'' (η := ηB) ⟨le_rfl,hcc.2⟩ he hLe ⟨hx.1,hx₁⟩
    (by norm_num [ηB]) k
  refine ⟨fun u hu => ?_,fun u v U hopen hall =>
    hline u v hopen (fun z hz => hbox (hall z hz)) (fun z hz => (hall z hz).1.2.2.1)⟩
  let v := advance F (power ε) ho k P u
  obtain ⟨hreg,hf,hz,hnext⟩ := hmain u (hbox hu) hu.1.2.2.1
  obtain ⟨hsym,hk'⟩ := hnext hu.1.1
  obtain ⟨hg',hm'⟩ := HD' le_rfl he hLe ⟨hx.1,hx₂⟩ k u (hbox hu)
  have hg'' := hg ha hb hag hx hx₅ hE.1 hE.2 hspace (g' := v.g) hu.2.1 (by rw [heq]; exact hg')
  obtain ⟨hF',hZ'⟩ := hR ⟨hx.1,hx₄⟩ hE.1 hE.2 hrat hq₀ (hq L hl₂ ho.pos ε he)
    hu.2.2.2.1 hu.2.2.2.2
  refine ⟨⟨hk',advance_support F _ ho k P u,hsym,hreg⟩,⟨?_,hz.trans hZ'⟩,hg'',hm',
    hm'.trans (hm ⟨hx.1,hx₆⟩ hE.1 hrat),advance_real F _ ho k P u hu.1.2.1⟩
  exact (moving_radius 10 L 0 0 κ hcc.1 hx.1 hrp v.R).trans
    ((mul_le_mul_of_nonneg_left hf zero_le).trans hF')

end
end ConformalQFT.Lattice.Moving
