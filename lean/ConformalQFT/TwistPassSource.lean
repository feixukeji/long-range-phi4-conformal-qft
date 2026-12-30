import ConformalQFT.TwistPassPairing
import ConformalQFT.TwistPassBounds

/-! A bounded atomic source consumes one fluctuation regulator on its
own support. This also bounds the source with its constant term removed. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

variable {κ α M : ℝ} {D : Finset Blk} {j : ℕ → Sm → ℝ} {j' : Sm → ℝ}

lemma atomic_exp (hk : 0 < κ) (ha : 0 < α) (D : Finset Blk) (M : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ j, Atomic D j M → ∀ ζ, Real.exp (j ζ) ≤ C * weight κ α D ζ := by
  obtain ⟨K,hK,h⟩ := cube_sobolev 6 (by decide)
  let β := min (3*κ) α
  have hβ : 0 < β := lt_min (by positivity) ha
  refine ⟨Real.exp (M^2*K/β),(Real.exp_pos _).le,fun j hj ζ => ?_⟩
  let φ := restrict D ζ
  let E := massEnergy φ + gradientEnergy φ
  have hm := CubeSobolev.mass_nn φ
  have hg := CubeSobolev.gradient_nn φ
  have he : 0 ≤ E := add_nonneg hm hg
  have hb : |j ζ| ≤ M*Real.sqrt (K*E) := by
    refine hj.bound ζ (Real.sqrt_nonneg _) ?_
    rintro x ⟨l,hl,hx⟩
    have ht := h φ ⟨l,hl⟩ (zeroIndex 2) x.ofLp hx
    unfold φ restrict at ht
    rw [trace_restrictSmooth ζ ⟨l,hl⟩ _ hx,show (zeroIndex 2).val = 0 from rfl,
      pa_zero,if_pos rfl] at ht
    exact (Real.le_sqrt_of_sq_le ht)
  have hb' := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)] at hb'
  have hj' : j ζ ≤ M^2*K/β + β*E := by
    have h₁ : (j ζ)^2 ≤ (M^2*K/β)*(β*E) := hb'.trans_eq (by field_simp)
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

lemma source_bounds (hk : 0 < κ) (ha : 0 < α) (hj : ∀ᶠ n in atTop, Atomic D (j n) M) :
    Tame κ α D 1 (fun n => exponent (j n)) ∧ Tame κ α D 1 (fun n => error (j n)) := by
  obtain ⟨C,hC,H⟩ := atomic_exp hk ha D M
  constructor
  · refine ⟨C,hC,hj.mono fun n hn => ⟨hn.exponent_meas,fun ζ => ?_⟩⟩
    change ‖(Real.exp (j n ζ) : ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs,Real.abs_exp,pow_one]
    exact H _ hn ζ
  refine ⟨C+1,by positivity,hj.mono fun n hn => ⟨hn.error_meas,fun ζ => ?_⟩⟩
  rw [error_norm,pow_one,add_mul,one_mul]
  refine (abs_sub ..).trans ?_
  rw [Real.abs_exp,abs_one]
  exact add_le_add (H _ hn ζ) (weight_one hk ha D ζ)

lemma exponent_moves (hj : Moves j j') :
    Moves (fun n => exponent (j n)) (exponent j') := by
  intro r hr φ ψ hφ
  exact (Complex.continuous_ofReal.tendsto _).comp (hj r hr hφ).rexp

lemma error_moves (hj : Moves j j') : Moves (fun n => error (j n)) (error j') := by
  intro r hr φ ψ hφ
  exact (exponent_moves hj r hr hφ).sub_const 1

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
