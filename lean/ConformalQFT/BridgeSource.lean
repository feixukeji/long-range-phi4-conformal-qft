import ConformalQFT.BridgeSwitch
import ConformalQFT.TwistedMajorant

/-! Bounds for compactly supported densities along a periodic path.
The variance estimate uses just the diagonal bound, including when the
source meets more than one copy of a fundamental cell. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory ProbabilityTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling
open FluctuationLaw (smearSource smearSource_measurable)
open Mesh.Quotient (source error expCost expCost_pos error_norm envelope_aux exp_powers)
open Mesh.Quotient.Marks (massAt)
open Volume (mass regionAt Located)
open private Volume.limit_gaussian from ConformalPhi4.Volume.Moment
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
set_option Elab.async false
attribute [local instance high] siteEq

variable {γ : Measure Sm} {j : Sm → ℝ} {u : E3 → ℝ} {M R C : ℝ} {B : Finset Blk}

lemma smear_estimate [IsProbabilityMeasure γ] (h : UV.Marked.Centered γ C) (hu : Ward1.BC u) :
    HasGaussianLaw (smearSource u) γ ∧ (∫ φ, smearSource u φ ∂γ) = 0 ∧
    Var[smearSource u;γ] ≤ C*(mass u)^2 := by
  have hc : 0 ≤ C := (integral_nonneg fun _ => sq_nonneg _).trans (h.diag 0)
  have hi (x : E3) := (h.gauss.hasGaussianLaw_eval x).memLp_two
  have hb (x y : E3) : |∫ ζ, (ζ:E3 → ℝ) x * (ζ:E3 → ℝ) y ∂γ| ≤ C := by
    refine abs_integral_le_integral_abs.trans ?_
    refine le_trans (b := ∫ ζ, (((ζ:E3 → ℝ) x)^2 + ((ζ:E3 → ℝ) y)^2)/2 ∂γ) ?_ ?_
    · refine integral_mono ((hi x).integrable_mul (hi y)).abs
        (((hi x).integrable_sq.add (hi y).integrable_sq).div_const _) fun ζ => ?_
      dsimp only
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ((ζ:E3 → ℝ) x + (ζ:E3 → ℝ) y),
        sq_nonneg ((ζ:E3 → ℝ) x - (ζ:E3 → ℝ) y)]
    erw [integral_div,integral_add (hi x).integrable_sq (hi y).integrable_sq]
    linarith only [h.diag x,h.diag y]
  obtain ⟨S,w,hw,ht⟩ := FluctuationLaw.exists_samples hu
  let Y := fun n => FluctuationLaw.sample (S n) (w n)
  have hg (n) : HasGaussianLaw (Y n) γ := (h.gauss.smul (w n)).hasGaussianLaw_fun_sum
  have hz (n) : ∫ ζ, Y n ζ ∂γ = 0 := by
    unfold Y FluctuationLaw.sample
    rw [integral_finsetSum _ (fun x _ => (h.gauss.hasGaussianLaw_eval x).integrable.const_mul _)]
    exact sum_eq_zero fun x _ => by rw [integral_const_mul,h.mean,mul_zero]
  refine Volume.limit_gaussian (Y := Y)
    (fun n => Finset.measurable_sum _ fun _ _ => (ev_meas_at _).const_mul _) hg hz ?_ ht
  intro n
  refine le_trans (b := C * (∑ x ∈ S n, |w n x|)^2) ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (hw n) _) hc)
  have hm (x y : E3) : Integrable (fun ζ : Sm =>
      w n x * (ζ:E3 → ℝ) x * (w n y * (ζ:E3 → ℝ) y)) γ :=
    ((hi x).const_mul _).integrable_mul ((hi y).const_mul _)
  rw [variance_eq_integral (hg n).aemeasurable,hz]
  simp only [sub_zero,Y,FluctuationLaw.sample,pow_two,sum_mul]
  simp only [mul_sum]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hm x y)]
  refine sum_le_sum fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => hm x y)]
  refine sum_le_sum fun y _ => ?_
  simp_rw [mul_mul_mul_comm (w n x) _ (w n y),integral_const_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hb _ _) (by positivity)

lemma envelope [IsProbabilityMeasure γ] (hj : Measurable j)
    (hg : HasGaussianLaw j γ) (hz : (∫ ζ, j ζ ∂γ) = 0)
    (hc : 0 ≤ C) (hM : 0 < M) (hm : M ≤ R) (hv : Var[j;γ] ≤ C*M^2) :
    ∃ r : Sm → ℝ, Volume.CubeBound γ r ∧
      ∀ ζ, ‖error j ζ‖ ≤ (expCost C R * M) * r ζ := by
  let A := C*(3*(R+1))^2/2
  have ha : 0 ≤ A := by unfold A; positivity
  let t := (R+1)/M
  have hv' : Var[j;γ]*(3*t)^2/2 ≤ A :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (sq_nonneg _)) zero_le_two).trans_eq
      (by unfold A t; field_simp)
  let r := fun ζ => max 1 (Real.exp (t * |j ζ|) / expCost C R)
  have ht (ζ) : Real.exp (t * |j ζ|) ≤ expCost C R * r ζ :=
    (div_le_iff₀' (expCost_pos _ _)).mp (le_max_right ..)
  have ht' : 1/M + 1 ≤ t := by
    unfold t
    rw [add_div]
    linarith [(one_le_div hM).mpr hm]
  refine ⟨r,envelope_aux hj hg hz ha hv',fun ζ => ?_⟩
  rw [error_norm,mul_comm (expCost C R),mul_assoc]
  refine (Mesh.End.exp_difference _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (ht ζ) hM.le))
  have hu : |j ζ| ≤ M * Real.exp (1/M * |j ζ|) := by
    rw [← div_le_iff₀' hM,one_div,← div_eq_inv_mul]
    linarith [Real.add_one_le_exp (|j ζ|/M)]
  refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add,← add_one_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ht' (abs_nonneg _))) hM.le

lemma source_mem {L a : ℕ} [NeZero a] [NeZero L] {W : Volume.Activities (a*L)} (ho : Odd L)
    (hw : Volume.Carries W B) (hj : Located B u) (Y) (hy : W Y ≠ 0) :
    Mesh.Quotient.exponent (smearSource u) ∈ Volume.localRing L (Y.image (Volume.parent a L)) :=
  (Volume.smear_local hj.1 (hw.source ho hj Y hy)).exp.complex_ofReal.exists_eq_measurable_comp

lemma source_powers [IsProbabilityMeasure γ] (hj : Measurable j)
    (hg : HasGaussianLaw j γ) (hz : (∫ ζ, j ζ ∂γ) = 0) :
    Volume.HasPowers γ (fun ζ => 1 + ‖Mesh.Quotient.exponent j ζ‖) ∧
    Volume.HasPowers γ (fun ζ => 1 + ‖error j ζ‖) := by
  have he : Measurable (Mesh.Quotient.exponent j) := hj.exp.complex_ofReal
  refine ⟨exp_powers hg hz he (fun ζ => ?_),exp_powers hg hz
    (he.sub measurable_const) (fun ζ => ?_)⟩
  · rw [Mesh.Quotient.exponent,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp]
    exact le_add_of_nonneg_left zero_le_one
  rw [error_norm]
  exact (abs_sub _ _).trans (by rw [Real.abs_exp,abs_one,add_comm])

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε : ℝ} (A : D.Dynamics P ε) (J : A.S.rg.Shell) {a : ℕ}

lemma shell_centered (ha : 3 ≤ a) (h : Periodic J.D.Γ ((a:ℝ)*P.L) γ) :
    UV.Marked.Centered γ N.K₁ := by
  refine ⟨h.centered.gauss,h.centered.mean,fun x => (h.centered.diag x).trans ?_⟩
  rw [tsum_eq_single (0 : Volume.Grid)]
  · rw [show DCutoff.shift ((a:ℝ)*P.L) 0 = 0 by ext; simp [DCutoff.shift]]
    exact J.D.gammaOrigin
  intro z hz
  by_contra hn
  have hh : Volume.InBox P.L 0 0 := by intro i; simp; positivity
  have he := image_contact (d := J.D) (a := a) P.odd.pos hh hh
    (by simpa only [sub_self,zero_add] using! hn)
  apply hz
  funext i
  have hb := he i
  simp only [Pi.zero_apply,sub_zero,zero_add,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg a : (0:ℤ) ≤ a)] at hb
  change z i = 0
  by_contra hi
  have := le_mul_of_one_le_right (Nat.cast_nonneg a : (0:ℤ) ≤ a)
    (show 1 ≤ |z i| from abs_pos.mpr hi)
  omega

lemma source_iterate (i : ℕ) :
    source P.L ε (smearSource u) i =
      smearSource (Volume.sourceAt P.L (dim ε) u i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [source,ih,Volume.sourceAt_succ]
    exact funext fun φ => Volume.smear_coarse (zero_lt_one.trans P.L1) _ _ φ

include A in
lemma mass_iterate (hm : mass u ≤ M) (i : ℕ) :
    mass (Volume.sourceAt P.L (dim ε) u i) ≤ massAt M i := by
  have h₁ : 4 ≤ (P.L:ℝ) := by linarith [P.large]
  have hd : 1/2 ≤ dim ε := by unfold dim; linarith [A.S.small.range.2]
  have h₂ : (P.L:ℝ)^(-dim ε) ≤ 1/2 := by
    rw [Real.rpow_neg (by positivity),one_div]
    refine inv_anti₀ (by norm_num) ?_
    refine le_trans (b := (4:ℝ)^(1/2:ℝ)) ?_ ?_
    · rw [← Real.sqrt_eq_rpow,Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) hd).trans
      (Real.rpow_le_rpow (by norm_num) h₁ (by linarith))
  rw [Volume.sourceAt_mass P.odd.pos,massAt]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₂ i) hm
    (integral_nonneg fun _ => abs_nonneg _) (by positivity)

end
end ConformalQFT.Lattice.Bridge
