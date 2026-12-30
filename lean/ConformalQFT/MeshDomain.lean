import ConformalQFT.MeshDisplay
import ConformalQFT.MeshAlpha
import ConformalQFT.MeshVacuum

/-! The small-coupling domain, with a moving comparison coupling `d`.
The size of the covariance and the allowed mesh kernel norm are chosen
before the blocking factor. -/
namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.Interpolation BMS.Order.StepReg
open scoped ENNReal ContDiff SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1500000

variable {n L σ : ℕ} {hσ : 2 ≤ σ} {A J κ κ' ε c d η : ℝ} {u : Input σ hσ}

def cov (F : ℝ → ℝ) (ε : ℝ) (L k : ℕ) :=
  Shell.covariance F (power ε) (scalingDimension ε) L k

def ct (F : ℝ → ℝ) (ε : ℝ) (L k : ℕ) :=
  (L:ℝ)^(-(2*scalingDimension ε))*cov F ε L (k+1) 0

/-- Input domain of the contour estimate, using the widest allowed mass interval. -/
def InBox (n L k : ℕ) (A κ ε c d η : ℝ) (u : Input σ hσ) : Prop :=
  InCouplingRange A d (1/6) u.g u.m ∧ KernelBound (L^k) A u.w ∧
  SupportedOnPolymers L 0 u.R ∧ (∀ X, IsPoly L 0 X → Reg n (u.R X)) ∧
  BMS.Order.globalFieldNorm n L 0 0 (activityRadius c d) κ u.R ≤ ENNReal.ofReal (A*d^(3/4-η)) ∧
  BMS.Order.globalZeroNorm n L 0 0 (referenceRadius L ε) u.R ≤ ENNReal.ofReal (A*d^(11/4-η))

lemma InBox.withoutR {k : ℕ} (hu : InBox n L k A κ ε c d η u) :
    InBox n L k A κ ε c d 0 u.withoutR := by
  refine ⟨hu.1,hu.2.1,fun _ _ _ => rfl,fun _ _ => Reg.const _,?_,?_⟩
  · simp [Input.withoutR,BMS.Order.globalFieldNorm,polymerNorm,BMS.Order.fieldNorm,QEstimate.jet_zero]
  · simp [Input.withoutR,BMS.Order.globalZeroNorm,polymerNorm,BMS.Order.zeroFieldNorm,QEstimate.jet_zero]

lemma bare_box (n L : ℕ) (A κ ε c d η : ℝ) (ha : 0 < A) {m : ℂ}
    (hm : ‖m‖ ≤ A*d^(2-1/6:ℝ)) (hd : 0 < d) :
    InBox n L 0 A κ ε c d η (bare σ hσ d m) := by
  refine ⟨⟨?_,hm⟩,?_,fun _ _ _ => rfl,fun _ _ => Reg.const _,?_,?_⟩
  · simp [bare]; positivity
  · intro p z
    simp [bare,ha.le]
  · simp [bare,BMS.Order.globalFieldNorm,polymerNorm,BMS.Order.fieldNorm,QEstimate.jet_zero]
  · simp [bare,BMS.Order.globalZeroNorm,polymerNorm,BMS.Order.zeroFieldNorm,QEstimate.jet_zero]

def Scales (n L : ℕ) (A J ε c d : ℝ) : Prop :=
  ε ∈ Ioc (0:ℝ) (1/5) ∧ (L:ℝ)^ε ≤ 2 ∧ d ∈ Ioc (0:ℝ) 1 ∧
  0 < c ∧ c ≤ BMS.Order.Stability.cap n J ∧ d*(L:ℝ)^4 ≤ BMS.Order.Stability.cap n J ^ 4 ∧
  (L:ℝ)^2*(A*d^(2-1/6:ℝ)) ≤ d ∧ (referenceRadius L ε / activityRadius c d)^n ≤ d^2

namespace Scales
variable (H : Scales n L A J ε c d)
include H
lemma ep : ε ∈ Ioc (0:ℝ) 1 := ⟨H.1.1,by linarith [H.1.2]⟩
lemma dp : 0 < d := H.2.2.1.1
lemma cp : 0 < c := H.2.2.2.1
lemma msmall : (L:ℝ)^2*(A*d^(2-1/6:ℝ)) ≤ d := H.2.2.2.2.2.2.1
lemma ratio : (referenceRadius L ε / activityRadius c d)^n ≤ d^2 := H.2.2.2.2.2.2.2
lemma hp : 0 < activityRadius c d := mul_pos H.cp (Real.rpow_pos_of_pos H.dp _)
lemma ref (hl : 1 ≤ L) : d * (referenceRadius L ε)^4 ≤ 1 := by
  obtain ⟨ht,ht'⟩ := BMS.Order.reference_bounds hl H.ep
  obtain ⟨hp,hp'⟩ := BMS.Order.Stability.cap_bounds n J
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le ht' 4) H.dp.le).trans
    (H.2.2.2.2.2.1.trans (pow_le_one₀ hp.le hp'))
lemma width_data (hJ : 1 ≤ J) (hl : 1 ≤ L) (star : Bool) :
    Width n J d (slope star d) (width star L ε c d) (d ^ tilt star) ∧
      slope star d * width star L ε c d ≤ L :=
  widths hJ H.cp hl H.2.2.1 H.ep H.2.2.2.2.1 H.2.2.2.2.2.1 star

lemma scaled (hl : 1 ≤ L) {g m : ℂ} (hgm : InCouplingRange A d (1/6) g m) :
    let g' := scalePower L (scalingDimension ε) 4*g
    let m' := scalePower L (scalingDimension ε) 2*m
    d/2 ≤ g'.re ∧ ‖g'‖ ≤ 3*d ∧ ‖m'‖ ≤ d := by
  simp only [scalePower,Nat.cast_ofNat,BMS.Order.StepReg.scale_four,
    show 3-2*scalingDimension ε = (3+ε)/2 by unfold scalingDimension; ring]
  exact (BMS.Order.local_couplings hl H.ep H.2.1 H.dp H.msmall hgm).2.2.2

lemma couples (hl : 1 ≤ L) {g m : ℂ} (hgm : InCouplingRange A d (1/6) g m)
    {F : ℝ → ℝ} {k : ℕ} (h₁ : |cov F ε L k 0| ≤ J) (h₂ : |cov F ε L (k+1) 0| ≤ J) :
    Couplings J A d (cov F ε L k 0) (ct F ε L k) g m := by
  obtain ⟨hr,hg,hm,_⟩ := BMS.Order.local_couplings hl H.ep H.2.1 H.dp H.msmall hgm
  refine ⟨hr,hg,hm,hgm.2,h₁,?_⟩
  have hp : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [H.1.2]
  rw [ct,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hl) (neg_nonpos.mpr (by positivity)))).trans h₂
end Scales

theorem cov_control {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) (A : ℝ) :
    ∃ J ≥ (1:ℝ), A ≤ J ∧ ∀ {L : ℕ}, 1 ≤ L → ∀ {ε : ℝ}, ε ∈ Ioc (0:ℝ) (1/5) →
      ∀ k : ℕ, Mesh.CovBound (L^k) J (cov F ε L k) := by
  obtain ⟨J,_,H⟩ := uniform_control hB hF hn
  refine ⟨control J A,big J A,geA J A,fun {L} hl {ε} he k => ?_⟩
  have h := (H _ (power_interval he) L hl k).2.2.1
  rw [dimension] at h
  exact fun z => ⟨(h z).1.trans (geK ..),(h z).2.trans
    (mul_le_mul_of_nonneg_right (geK ..) (sq_nonneg _))⟩

lemma kernel_mono {H : ℕ} {w : Kernels} (h : KernelBound H A w) (hle : A ≤ J) :
    KernelBound H J w := fun p z => ⟨(h p z).1,(h p z).2.trans hle⟩

theorem domain_input (hn : 1 ≤ n) (hs : 4 ≤ σ) (hl : 1 ≤ L) (hJ : 1 ≤ J) (haJ : A ≤ J)
    (ha : 0 < A) (hk : 0 < κ) (hk' : κ' ∈ Ioc 0 κ) :
    ∃ D > (0:ℝ), ∀ {ε d c η : ℝ}, Scales n L A J ε c d →
    ∀ {k : ℕ} {F : ℝ → ℝ}, Mesh.CovBound (L^k) J (cov F ε L k) → |cov F ε L (k+1) 0| ≤ J →
      Odd L → ∀ (u : Input σ hσ), InBox n L k A κ ε c d η u →
      ∀ {star z r}, Fits star d η z r →
      Contour.inputSum star n (L^k) L (width star L ε c d) κ (fluctuationStrength L ε κ')
        (cov F ε L k) (ct F ε L k) u z ≤ ENNReal.ofReal (D * powers r) := by
  obtain ⟨D,hD,H⟩ := Contour.input_bound (hσ := hσ) hn hs hl hJ ha hk hk'
  refine ⟨D,hD,?_⟩
  intro ε d c η hs' k F hC hc ho u hu star z r hz
  exact H ho.pow hs'.ep hs'.2.2.1 hs'.cp hs'.2.2.2.2.1 hs'.2.2.2.2.2.1 hs'.ratio u
    (hs'.couples hl hu.1 (hC 0).1 hc) (kernel_mono hu.2.1 haJ) hC hu.2.2.2.1
    hu.2.2.2.2.1 hu.2.2.2.2.2 hz

end
end ConformalQFT.Lattice.Mesh.Contour
