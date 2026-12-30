import ConformalPhi4.Limit.UV

/-! 余项空间到固定场值及抽取喷射的连续性。所有界在同一轨道盒上，
由 B6 控制积分之后的九阶喷射。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {X : Finset Blk}

lemma rem_norm (A : D.Dynamics P ε) (R : A.S.rg.Rem) (hx : IsPoly P.L 0 X) :
    fieldNorm A.S.rg.h P.κ (R.val X) ≤ ENNReal.ofReal (‖R‖ / ε^2) ∧
    zeroFieldNorm A.S.rg.t (R.val X) ≤ ENNReal.ofReal ‖R‖ := by
  have hε := A.S.small.range.1
  have h := A.S.rg.norm_rem R
  constructor
  · rw [ENNReal.ofReal_div_of_pos (by positivity)]
    apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr
    rw [mul_comm,h]
    exact (mul_le_mul_of_nonneg_left (le_polymerNorm P.odd.pos le_rfl hx
      (fun Y => fieldNorm A.S.rg.h P.κ (R.val Y))) zero_le).trans (le_max_left _ _)
  · rw [h]
    exact (le_polymerNorm P.odd.pos le_rfl hx
      (fun Y => zeroFieldNorm A.S.rg.t (R.val Y))).trans (le_max_right _ _)

lemma value_bound {σ : ℕ} {hσ : 2 ≤ σ} {f : BMS.Field σ hσ X → ℂ} {h κ b : ℝ}
    (hf : Regular f) (hb : 0 ≤ b) (ht : fieldNorm h κ f ≤ ENNReal.ofReal b)
    (φ : BMS.Field σ hσ X) : ‖f φ‖ ≤ b * largeReg κ φ := by
  obtain ⟨U,rfl⟩ := hf
  have he := value_le_zero (U.shift φ) h
  rw [zeroFieldNorm,fieldJet_shift,add_zero] at he
  have hv : ENNReal.ofReal ‖U φ‖ ≤ fieldJet h U φ := by simpa only [Activity.shift,add_zero] using he
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb (show 0 ≤ largeReg κ φ from (Real.exp_pos _).le))).mp
  rw [ENNReal.ofReal_mul hb]
  exact hv.trans ((fieldJet_le_fieldNorm_mul _ _ _ _).trans (mul_le_mul_of_nonneg_right ht zero_le))

theorem rem_converges (A : D.Dynamics P ε) (k : ℕ) (hx : IsPoly P.L 0 X)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
    Converges A fun i => (state A k i).R X φ := by
  apply Converges.of_bound (b := 1/2 * A.S.rg.r / ε^2 * largeReg P.κ φ)
  intro i j
  let R := (track A k i-track A k j).2.2.1
  have hr : ‖R‖ ≤ (1-ε)^(min i.1 j.1) * (1/2) * A.S.rg.r :=
    (A.S.rg.coord (track A k i-track A k j)).2.2.1.trans
      (mul_le_mul_of_nonneg_right (track_diff A k i j) A.S.rg.rp.le)
  have h := value_bound ((A.S.rg.rem_class R).regular X hx) (by positivity) (rem_norm A R hx).1 φ
  change ‖R.val X φ‖ ≤ _
  refine h.trans ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hr
    (sq_nonneg ε)) (Real.exp_pos _).le).trans_eq ?_)
  unfold largeReg; ring

def av (A : D.Dynamics P ε) (R : A.S.rg.Rem) (X : Finset Blk) :=
  averagedR A.J.M.P (fun ζ => restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ) (R.val X)

def jetPrice (A : D.Dynamics P ε) (X : Finset Blk) :=
  P.K₀ * 2^X.card * (1 + (A.S.rg.t/A.S.rg.h)^9 / ε^2)

set_option maxHeartbeats 850000 in
theorem rem_average (A : D.Dynamics P ε) (R : A.S.rg.Rem) (hx : IsPoly P.L 0 X) :
    (∀ φ, Integrable (fun ζ => R.val X (restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ + φ)) A.J.M.P) ∧
    ContDiff ℝ 9 (av A R X) ∧
    zeroFieldNorm A.S.rg.t (av A R X) ≤ ENNReal.ofReal (jetPrice A X * ‖R‖) := by
  obtain ⟨U,hU⟩ := (A.S.rg.rem_class R).regular X hx
  obtain ⟨hf,hz⟩ := rem_norm A R hx
  rw [← hU] at hf hz
  let a := (A.S.rg.t/A.S.rg.h)^9
  have ht : 0 ≤ A.S.rg.t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hh := h_positive A
  have ha : 0 ≤ a := by unfold a; positivity
  have hu := add_le_add hz (mul_le_mul_of_nonneg_left hf (zero_le (a := ENNReal.ofReal a)))
  have hb := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩) hu
  obtain ⟨hi,hc,_,h⟩ := A.local_est.taylorFluctuation 0 X hx U hb
  unfold av averagedR
  rw [← hU]
  refine ⟨hi,hc,h.trans ?_⟩
  have hk := P.kp
  have he : jetPrice A X * ‖R‖ = P.K₀ * 2^X.card * (‖R‖ + a * (‖R‖/ε^2)) := by
    unfold jetPrice a; ring
  rw [he,ENNReal.ofReal_mul (show 0 ≤ P.K₀ * 2^X.card by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul ha]
  exact mul_le_mul_of_nonneg_left hu zero_le

lemma av_sub (A : D.Dynamics P ε) (R S : A.S.rg.Rem) (hx : IsPoly P.L 0 X) :
    av A (R-S) X = av A R X - av A S X := by
  funext φ
  exact integral_sub ((rem_average A R hx).1 φ) ((rem_average A S hx).1 φ)

lemma op_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Seminorm ℝ E}
    {C t b : ℝ} (hC : 0 < C) (hp : ∀ v, p v ≤ C * ‖v‖) (ht : 0 < t)
    (hb : 0 ≤ b) {f : E → ℂ} (h : activityJet p t f 0 ≤ ENNReal.ofReal b)
    {d : ℕ} (hd : d ≤ 9) :
    ‖iteratedFDeriv ℝ d f 0‖ ≤ C^d * ((t^d / d.factorial)⁻¹ * b) := by
  apply opNorm_of_sharp hC hp (by positivity)
  have he := (single_le_sum (f := fun n => ENNReal.ofReal (t^n / n.factorial) *
    sharp p (iteratedFDeriv ℝ n f 0)) (fun _ _ => zero_le)
      (mem_range.mpr (show d < 10 by omega))).trans h
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos (by positivity),
    mul_comm _ (ENNReal.ofReal b),← div_eq_mul_inv]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
    (Or.inl ENNReal.ofReal_ne_top),mul_comm]
  exact he

theorem jet_converges (A : D.Dynamics P ε) (k : ℕ) (hx : IsPoly P.L 0 X)
    {d : ℕ} (hd : d ≤ 9) :
    Converges A fun i => iteratedFDeriv ℝ d (av A (track A k i).2.2.1 X) 0 := by
  obtain ⟨C,hC,hc⟩ := A.trace_bound hx.2
  have ht : 0 < A.S.rg.t := Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _
  let L := (C+1)^d * ((A.S.rg.t^d/d.factorial)⁻¹ * jetPrice A X)
  have hL : 0 ≤ L := by
    have := h_positive A
    have := P.kp
    unfold L jetPrice; positivity
  refine Converges.of_bound (A := A) (f := fun i => iteratedFDeriv ℝ d (av A (track A k i).2.2.1 X) 0) (b := L * (1/2*A.S.rg.r)) ?_
  intro i j
  let R := (track A k i).2.2.1
  let S := (track A k j).2.2.1
  have hr : ‖R-S‖ ≤ (1-ε)^(min i.1 j.1) * (1/2) * A.S.rg.r :=
    (A.S.rg.coord (track A k i-track A k j)).2.2.1.trans
      (mul_le_mul_of_nonneg_right (track_diff A k i j) A.S.rg.rp.le)
  have hh (v) := ((rem_average A v hx).2.1.of_le (by exact_mod_cast hd : (d : WithTop ℕ∞) ≤ 9)).contDiffAt
    (x := 0)
  have hj : 0 ≤ jetPrice A X := by
    have := h_positive A
    have := P.kp
    unfold jetPrice; positivity
  have h := op_bound (show 0 < C+1 by positivity) (fun v => (hc v).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))
    ht (mul_nonneg hj (norm_nonneg (R-S))) (rem_average A (R-S) hx).2.2 hd
  rw [av_sub A R S hx,iteratedFDeriv_sub_apply (i := d) (hh R) (hh S)] at h
  refine h.trans (le_trans ?_ ((mul_le_mul_of_nonneg_left hr hL).trans_eq ?_))
  · unfold L; exact le_of_eq (by ring)
  · ring

end
end ConformalPhi4.Limit
