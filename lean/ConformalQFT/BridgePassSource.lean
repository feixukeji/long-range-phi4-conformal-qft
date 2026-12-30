import ConformalQFT.BridgeAgree
import ConformalQFT.TwistPassRun

/-! A compactly supported density uses one fluctuation regulator.
The continuity estimate only sees the blocks carrying the density. -/
namespace ConformalQFT.Lattice.Bridge.Pass
open MeasureTheory Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Mesh (restrict)
open Mesh.Quotient (exponent error error_norm)
open Mesh.Quotient.Ordinary (Moves weight weight_one Tame)
open FluctuationLaw (smearSource smearSource_measurable)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200
set_option Elab.async false

variable {B : Finset Blk} {j : E3 → ℝ} {κ α : ℝ}

lemma smear_bound (hj : Volume.Located B j) (ζ : Sm) {R : ℝ}
    (hR : ∀ b ∈ B, ∀ x ∈ Flow.FC.cube b.pos, |(ζ : E3 → ℝ) x| ≤ R) :
    |smearSource j ζ| ≤ Volume.mass j * R := by
  rw [Volume.mass,← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono
    (hj.1.mul_cont (sm_cont ζ)).integrable.abs (hj.1.integrable.abs.mul_const _) fun x => ?_)
  rw [abs_mul]
  by_cases hx : j x = 0
  · simp [hx]
  obtain ⟨b,hb,hx'⟩ := hj.2 _ hx
  exact mul_le_mul_of_nonneg_left (hR b hb x hx') (abs_nonneg _)

lemma smear_moves (hj : Volume.Located B j) :
    Moves (fun _ => smearSource j) (smearSource j) := by
  intro r hr φ ψ hφ
  obtain ⟨D,_,hD⟩ := trace_bound_uniform (X := B) (hσ := by decide) (by decide : 4 ≤ 6)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun n => Volume.mass j * (D * ‖restrict B (φ n) - restrict B ψ‖))
    (fun _ => dist_nonneg) (fun n => ?_) ?_
  · have he : smearSource j (φ n) - smearSource j ψ = smearSource j (φ n - ψ) := by
      rw [smearSource,smearSource,← integral_sub (hj.1.mul_cont (sm_cont _)).integrable
        (hj.1.mul_cont (sm_cont _)).integrable]
      exact integral_congr_ae (ae_of_all _ fun x => (mul_sub (j x) _ _).symm)
    rw [Real.dist_eq,he,restrict,← map_sub]
    refine smear_bound hj _ fun b hb x hx => ?_
    have h := trace_le_direction (restrictSmooth 6 (by decide) B (φ n - ψ)) ⟨b,hb⟩ (zeroIndex 2) hx
    rw [trace_restrictSmooth _ _ _ hx,show (zeroIndex 2).val = 0 from rfl,pa_zero] at h
    exact h.trans (hD _)
  simpa only [sub_self,norm_zero,mul_zero] using
    ((((hφ B).sub_const (restrict B ψ)).norm.const_mul D).const_mul (Volume.mass j))

lemma smear_exp (hk : 0 < κ) (ha : 0 < α) (hj : Volume.Located B j) :
    ∃ C ≥ (0:ℝ), ∀ ζ, Real.exp (smearSource j ζ) ≤ C * weight κ α B ζ := by
  obtain ⟨K,hK,h⟩ := cube_sobolev 6 (by decide)
  let M := Volume.mass j
  let β := min (3*κ) α
  have hβ : 0 < β := lt_min (by positivity) ha
  refine ⟨Real.exp (M^2*K/β),(Real.exp_pos _).le,fun ζ => ?_⟩
  let φ := restrict B ζ
  let E := massEnergy φ + gradientEnergy φ
  have hm := CubeSobolev.mass_nn φ
  have hg := CubeSobolev.gradient_nn φ
  have he : 0 ≤ E := add_nonneg hm hg
  have hb : |smearSource j ζ| ≤ M*Real.sqrt (K*E) := by
    refine smear_bound hj ζ fun l hl x hx => ?_
    have ht := h φ ⟨l,hl⟩ (zeroIndex 2) x hx
    unfold φ restrict at ht
    rw [trace_restrictSmooth ζ ⟨l,hl⟩ _ hx,show (zeroIndex 2).val = 0 from rfl,
      pa_zero,if_pos rfl] at ht
    exact Real.le_sqrt_of_sq_le ht
  have hb' := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)] at hb'
  have hj' : smearSource j ζ ≤ M^2*K/β + β*E := by
    have h₁ : (smearSource j ζ)^2 ≤ (M^2*K/β)*(β*E) := hb'.trans_eq (by field_simp)
    have h₂ : 0 ≤ M^2*K/β := by positivity
    by_contra! hgt
    nlinarith only [h₁,mul_self_lt_mul_self (add_nonneg h₂ (mul_nonneg hβ.le he)) hgt,
      sq_nonneg (M^2*K/β - β*E)]
  rw [weight,fluctReg,largeReg,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  refine hj'.trans (add_le_add le_rfl ?_)
  unfold E
  rw [add_comm (massEnergy φ),mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left ..) hg)
    (mul_le_mul_of_nonneg_right (min_le_right ..) hm)

lemma source_bounds (hk : 0 < κ) (ha : 0 < α) (hj : Volume.Located B j) :
    Tame κ α B 1 (fun _ => Mesh.Quotient.exponent (smearSource j)) ∧
    Tame κ α B 1 (fun _ => error (smearSource j)) := by
  obtain ⟨C,hC,H⟩ := smear_exp hk ha hj
  have hm := (smearSource_measurable hj.1).exp.complex_ofReal
  constructor
  · refine ⟨C,hC,Eventually.of_forall fun _ => ⟨hm,fun ζ => ?_⟩⟩
    change ‖(Real.exp (smearSource j ζ) : ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs,Real.abs_exp,pow_one]
    exact H ζ
  refine ⟨C+1,by positivity,Eventually.of_forall fun _ =>
    ⟨hm.sub measurable_const,fun ζ => ?_⟩⟩
  rw [error_norm,pow_one,add_mul,one_mul]
  refine (abs_sub ..).trans ?_
  rw [Real.abs_exp,abs_one]
  exact add_le_add (H ζ) (weight_one hk ha B ζ)

end
end ConformalQFT.Lattice.Bridge.Pass
