import ConformalQFT.TwistGainProjection

/-! Cost of a single term after subtraction. The mean is taken at the
zero background. On a singleton the uncancelled value is proportional
to the zero-field Wick correction. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Gain
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Activities Supported At along children parent down)
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
attribute [local instance high] siteEq
attribute [local irreducible] System.run Shell.covariance meshPotential

variable {a : ℕ} [NeZero a] {S : System} [NeZero S.L] {g m x A w : ℝ} {k : ℕ}
    {W : Activities (a*S.L)} {Y : Finset (Volume.Site (a*S.L))}
    {γ : Measure Sm} {u : Sm → ℂ} {hA : 1 ≤ A} (P : Params hA S x g m k)

omit [NeZero a] [NeZero S.L] in
lemma coeff_norm {N : ℕ} (Y : Finset (Volume.Site N)) (γ : Measure Sm) (u : Sm → ℂ) :
    ‖coeff γ Y u‖ ≤ ‖avg γ u 0‖ := by
  unfold coeff
  split
  · exact le_rfl
  simp

omit [NeZero a] [NeZero S.L] in
private lemma factor {n : ℕ} (hn : 0 < n) (hw : 0 ≤ w) :
    w*2^n + (w*2^n)*2^n ≤ 8^n*w := by
  have h₂ : (1:ℝ) ≤ 2^n := one_le_pow₀ one_le_two
  have h₄ : (2:ℝ) ≤ 2^n := le_self_pow₀ one_le_two hn.ne'
  have he : (8:ℝ)^n = 2^n * (2^n * 2^n) := by rw [← mul_pow,← mul_pow]; norm_num
  rw [he]
  have h₁ : w*2^n ≤ w*2^n*2^n := le_mul_of_one_le_right (by positivity) h₂
  linarith only [h₁,mul_le_mul_of_nonneg_left h₄ (show 0 ≤ w*2^n*2^n by positivity)]

include P
omit [NeZero S.L] [NeZero a] in
lemma residual_zero {N : ℕ} [NeZero N] {Y : Finset (Volume.Site N)} (hy : Y.card = 1)
    (hu : NineBound (rad S x) (4*S.κ) Y (avg γ u) (w*2^Y.card)) :
    ‖residual γ S g m k Y u 0‖ ≤ w/512 := by
  have hh := hu.at_zero P.pos.le
  rw [hy,pow_one] at hh
  rw [residual,coeff,if_pos (by omega),← mul_one (avg γ u 0),mul_assoc,one_mul,
    ← mul_sub,norm_mul]
  exact (mul_le_mul hh (tilde_zero P hy) (norm_nonneg _)
    ((norm_nonneg _).trans hh)).trans_eq (by ring)

omit [NeZero S.L] [NeZero a] in
lemma residual_jet {N : ℕ} [NeZero N] {Y : Finset (Volume.Site N)}
    (hy : 0 < Y.card) (hw : 0 ≤ w)
    (hu : NineBound (rad S x) (4*S.κ) Y (avg γ u) (w*2^Y.card)) :
    NineBound (rad S x) (4*S.κ) Y (residual γ S g m k Y u) (8^Y.card*w) := by
  have ht := (coeff_norm Y γ u).trans (hu.at_zero P.pos.le)
  exact (hu.sub ((tilde_bound P Y).smul (coeff γ Y u))).mono
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (by positivity))).trans (factor hy hw))

theorem piece_bound (hl : 180 ≤ S.L) (hgap : 8*(16:ℝ)^9 ≤ (S.L:ℝ)^5)
    (hc : 4*(S.L:ℝ)^(1-2*scalingDimension S.ε) ≤ 1/2) (hr : 2*rate S ≤ 1)
    (ht : rate S*(5 + fee P.kap / S.c) ≤ 1/256)
    (hs : Supported W) (ha : At 0 W) (hw : 0 ≤ w)
    (hu : NineBound (rad S x) (4*S.κ) Y (avg γ (W Y)) (w*2^Y.card)) :
    NineBound (2*rad S x) S.κ (parents a S.L Y) (piece γ S g m k W Y)
      (pay S.L Y.card (parents a S.L Y).card w) := by
  by_cases hz : W Y = 0
  · rw [piece_zero hz]
    exact (NineBound.zero _ _ _).mono (pay_nn _ _ _ hw)
  have hconn : Cluster.Conn Volume.Adj Y := by_contra fun h => hz (hs Y h)
  have h0 : 0 ∈ Y := by_contra fun h => hz (ha Y h)
  have hn := Finset.card_pos.mpr hconn.1
  have hj := residual_jet P hn hw hu
  by_cases h1 : Y.card = 1
  · have he := central hl hconn h0 (by omega)
    have hpay : pay S.L Y.card (parents a S.L Y).card w = w/8 := by
      rw [h1,he,card_singleton,pay_single S.odd.pos]
    rw [hpay]
    exact single P hc hr (subset_children Y) hw hj (by omega) ht he h1 (residual_zero P h1 hu)
  exact (ordinary P hc hr (subset_children Y) hw hj card_image_le).mono
    (pay_gap S.odd.pos hgap hn (collapse hl hconn h0 h1) hw)

end
end ConformalQFT.Lattice.Mesh.Quotient.Gain
