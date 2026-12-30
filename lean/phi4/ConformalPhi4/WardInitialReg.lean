import ConformalPhi4.WardInitialRegion
import ConformalPhi4.WardWeightedActivity
import ConformalPhi4.PotBd

/-! Field translation at arbitrary input weight. Only finitely many
blocks incur a regulator cost, uniformly in N. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Volume EndPoint Classical
set_option maxHeartbeats 1300000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m R M : ℝ} {A : D.Dynamics P ε} {B X : Finset Blk} {r n : ℕ} {f : Test}
  {j : E3 → ℝ} {L : ℕ} {k : Family A}

def translate (A : D.Dynamics P ε) (H : Sm) (w : Data A) : Data A :=
  fun X φ => w X (φ + restrictSmooth A.S.rg.σ A.S.rg.hσ X H)

def BoundedTest (R M : ℝ) (f : Test) :=
  tsupport f ⊆ Metric.closedBall 0 R ∧ 0 ≤ M ∧
  ∀ a ∈ mi 6, ∀ x, |(pa a (raw f) : E3 → ℝ) x| ≤ M

lemma BoundedTest.compact (hf : BoundedTest R M f) : HasCompactSupport f :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hf.1

lemma boundedTest_of_compact (hf : HasCompactSupport f) :
    ∃ R M, BoundedTest R M f := by
  obtain ⟨R,hR⟩ := hf.isBounded.subset_closedBall (0:R3)
  choose K hK hx using fun a => CD.ex_sup (pw_cpt (raw_compact hf) (wd a))
  refine ⟨R,∑ a ∈ mi 6, K a,hR,sum_nonneg fun _ _ => hK _,fun a ha x => ?_⟩
  rw [pa_wd]
  exact (hx a x).trans (single_le_sum (f := K) (fun _ _ => hK _) ha)

abbrev offset (A : D.Dynamics P ε) (n : ℕ) (f : Test) :=
  H D (dim_lower A) P.L1.le n f

theorem offset_qI (A : D.Dynamics P ε) (n : ℕ) (hf : BoundedTest R M f)
    (x : Blk) (a : Fin 3 → ℕ) (ha : a ∈ mi 6) :
    qI x (pa a) (offset A n f) ≤ (D.massD [] * M)^2 := by
  have h := hf.2.2 a ha
  simp_rw [pa_wd] at h
  unfold qI
  rw [pa_wd]
  have hc : IntegrableOn (fun _ => (D.massD [] * M)^2) (cb x) := integrableOn_const (by simp [cb_vol])
  refine (integral_mono (sq_int x _) hc (fun y =>
    (sq_le_sq.mpr ?_))).trans_eq ?_
  · exact (H_bound D (dim_lower A) P.L1.le (dim_upper A) n _ hf.2.1 h y).trans (le_abs_self _)
  · simp [Measure.real]

theorem offset_off (A : D.Dynamics P ε) (n : ℕ) (hf : BoundedTest R M f)
    (hr : R+2 ≤ (r:ℝ)) {x : Blk} (hx : x.lev = 0) (hn : x ∉ blocks r) (a : Fin 3 → ℕ) :
    qI x (pa a) (offset A n f) = 0 := by
  let S := {z : E3 | R+1 < ‖euclid z‖}
  have hS : IsOpen S := isOpen_lt continuous_const euclid.continuous.norm
  have hz : ∀ z ∈ S, (offset A n f : E3 → ℝ) z = 0 := by
    intro z h
    by_contra hv
    obtain ⟨y,hy,ht⟩ := H_support D (dim_lower A) P.L1.le n f hv
    have he := (dist_triangle (euclid z) y 0).trans
      (add_le_add ht (Metric.mem_closedBall.mp (hf.1 hy)))
    rw [dist_zero_right,add_comm (1:ℝ)] at he
    exact not_lt.mpr he h
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem (cb_meas x)] with y hy
  change (pa a (offset A n f) : E3 → ℝ) y ^ 2 = 0
  rw [pa_loc hS a hz y ?_,zero_pow (by decide : 2 ≠ 0)]
  change R+1 < ‖euclid y‖
  by_contra! h
  apply hn
  rw [show x = Blk.mk 0 x.pos from Blk.ext hx rfl]
  refine mem_blocks.mpr fun i => ?_
  have hv : |y i| ≤ ‖euclid y‖ := PiLp.norm_apply_le (euclid y) i
  have hb := abs_le.mp (mem_cube.mp (cb_sub_cube hy) i)
  have ht : |(x.pos i : ℝ)| ≤ r := by
    rw [abs_le]
    have := abs_le.mp hv
    constructor <;> linarith
  exact_mod_cast ht

def shiftCost (D : DCutoff) (κ M : ℝ) (r : ℕ) :=
  Real.exp ((blocks r).card * (2*κ * ((mi 6).card * (D.massD [] * M)^2)))

theorem offset_reg (A : D.Dynamics P ε) (n : ℕ) (hf : BoundedTest R M f)
    (hr : R+2 ≤ (r:ℝ)) (hx : Level X) :
    largeReg (2*P.κ) (restrictSmooth A.S.rg.σ A.S.rg.hσ X (offset A n f)) ≤
      shiftCost D P.κ M r := by
  rw [largeReg_restrictSmooth,← Real.exp_sum,shiftCost,Real.exp_le_exp]
  let t := (mi 6).filter fun a => a ≠ 0
  let b := fun x => 2*P.κ * ∑ a ∈ t, qI x (pa a) (offset A n f)
  have hp := P.κp
  have hb (x) (_ : x ∈ blocks r) : b x ≤ 2*P.κ * ((mi 6).card * (D.massD [] * M)^2) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_sum (fun a ha => offset_qI A n hf x a (mem_filter.mp ha).1)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (sq_nonneg _)
  change ∑ x ∈ X, b x ≤ _
  rw [← sum_filter_of_ne (p := fun x => x ∈ blocks r) (fun x h hx' =>
    by_contra fun hn => hx' (by simp [b,offset_off A n hf hr (hx x h) hn]))]
  refine (sum_le_sum_of_subset_of_nonneg (show X.filter (· ∈ blocks r) ⊆ blocks r from
    fun _ h => (mem_filter.mp h).2) (fun x _ _ => mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => qI_nonneg _ _ _))).trans ?_
  exact (sum_le_sum hb).trans_eq (by rw [sum_const,nsmul_eq_mul])

lemma move_large (p : ℝ) {w : Data A} (h : AtMark A 0 B w) {C : ℝ} {H : Sm}
    (hC : ∀ X, Level X → largeReg (2*P.κ) (restrictSmooth A.S.rg.σ A.S.rg.hσ X H) ≤ C) :
    large A 0 p (2*P.κ) (translate A H w) ≤ ENNReal.ofReal C * large A 0 p P.κ w := by
  unfold large globalFieldNorm
  rw [← polymerNorm_mul]
  refine polymerNorm_mono_poly fun X hx => fieldNorm_le_of_jet fun φ => ?_
  let ζ := restrictSmooth A.S.rg.σ A.S.rg.hσ X H
  obtain ⟨K,hK⟩ := h.2.2 X
  have he : translate A H w X = (K.shift ζ).toFun := by
    funext x
    rw [translate,← hK,add_comm]; rfl
  rw [he,← hK,fieldJet_shift,mul_comm (ENNReal.ofReal C),mul_assoc]
  refine (fieldJet_le_fieldNorm_mul _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  rw [← ENNReal.ofReal_mul' (show 0 ≤ largeReg (2*P.κ) φ from (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal ((largeReg_add_le P.κp.le ζ φ).trans
    (mul_le_mul_of_nonneg_right (hC X hx.2) (Real.exp_pos _).le))

lemma star_le_large (A : D.Dynamics P ε) (hs : P.starCost * ε^(9/4:ℝ) ≤ 1)
    (w : Data A) (κ : ℝ) : Volume.star A 0 0 w ≤ large A 0 0 κ w := by
  have ht : A.S.rg.t ≤ A.S.rg.h := by
    rw [← div_le_one (A.radius_pos)]
    by_contra! h
    exact not_lt.mpr (A.S.ratio.trans hs) (one_lt_pow₀ h (by decide))
  have hp : 0 ≤ A.S.rg.t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold Volume.star large globalFieldNorm globalZeroNorm
  refine polymerNorm_mono_poly fun X _ => ?_
  have hu := fieldJet_le_fieldNorm_mul A.S.rg.h κ (w X) 0
  have h0 : largeReg κ (0 : BMS.Field A.S.rg.σ A.S.rg.hσ X) = 1 := by
    simp [largeReg,gradientEnergy]
  rw [h0,ENNReal.ofReal_one,mul_one] at hu
  refine le_trans ?_ hu
  unfold zeroFieldNorm fieldJet activityJet
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp ht j) (Nat.cast_nonneg j.factorial))) zero_le


end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
