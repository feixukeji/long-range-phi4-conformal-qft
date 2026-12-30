import ConformalPhi4.BMSIntegralJet
import ConformalPhi4.BMSOrbitVacuum

/-! 由 B2(i) 在 Sobolev 单位球上的界，取得闭块迹的连续性。 -/
open MeasureTheory Finset
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Classical
noncomputable section
variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}

theorem trace_le_direction (φ : Field σ hσ X) (x : X) (a : {a // a ∈ mi 2})
    {y : E3} (hy : y ∈ cube x.val.pos) :
    |fieldTrace φ x a y| ≤ directionNorm σ hσ X φ := by
  have h := Seminorm.le_finset_sup_apply (i := (x,a)) (mem_univ _)
    (p := fun xa => (normSeminorm ℝ C(↥(cube xa.1.val.pos), ℝ)).comp (traceL xa.1 xa.2))
    (x := φ)
  exact (ContinuousMap.norm_coe_le_norm (traceL x a φ) ⟨y,hy⟩).trans h

theorem trace_sum (φ ψ : Field σ hσ X) (x : X) (a : {a // a ∈ mi 2})
    {y : E3} (hy : y ∈ cube x.val.pos) :
    fieldTrace (φ+ψ) x a y = fieldTrace φ x a y + fieldTrace ψ x a y :=
  congrArg (fun f : C(↥(cube x.val.pos), ℝ) => f ⟨y,hy⟩) (map_add (traceL x a) φ ψ)

theorem trace_scale (c : ℝ) (φ : Field σ hσ X) (x : X) (a : {a // a ∈ mi 2})
    {y : E3} (hy : y ∈ cube x.val.pos) :
    fieldTrace (c • φ) x a y = c * fieldTrace φ x a y :=
  congrArg (fun f : C(↥(cube x.val.pos), ℝ) => f ⟨y,hy⟩) (map_smul (traceL x a) c φ)

private theorem unit_energy (φ : Field σ hσ X) (hφ : ‖φ‖ ≤ 1) :
    gradientEnergy φ ≤ (X.card:ℝ) * (mi σ).card ∧ massEnergy φ ≤ X.card := by
  have h (x : X) (a : {a // a ∈ mi σ}) : ‖(φ.val.ofLp x).ofLp a‖^2 ≤ 1 := by
    have ha := (PiLp.norm_apply_le (φ.val.ofLp x) a).trans ((PiLp.norm_apply_le φ.val x).trans hφ)
    exact pow_le_one₀ (norm_nonneg _) ha
  constructor
  · refine le_trans (b := ∑ _x : X, ∑ _a : {a // a ∈ mi σ}, (1:ℝ)) ?_ (by simp)
    unfold gradientEnergy
    refine sum_le_sum fun x _ => sum_le_sum fun a _ => ?_
    split_ifs
    · exact zero_le_one
    · exact h x a
  · refine le_trans (b := ∑ _x : X, (1:ℝ)) ?_ (by simp)
    exact sum_le_sum fun x _ => h x _

def TraceBound (σ : ℕ) (hσ : 2 ≤ σ) (X : Finset Blk) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : Field σ hσ X, directionNorm σ hσ X φ ≤ C * ‖φ‖

theorem traceBound_of_B2 {κ α K : ℝ} (hk : 0 ≤ κ) (ha : 0 ≤ α) (hp : 0 ≤ K)
    (H : ∀ φ : Field σ hσ X, directionNorm σ hσ X φ ≤ K * fluctReg κ α φ) :
    TraceBound σ hσ X := by
  let C := K * (Real.exp (κ * (X.card * (mi σ).card : ℝ)) * Real.exp (α * X.card))
  have h (φ : Field σ hσ X) (hφ : ‖φ‖ ≤ 1) : directionNorm σ hσ X φ ≤ C := by
    obtain ⟨hg,hm⟩ := unit_energy φ hφ
    refine (H φ).trans ?_
    unfold C fluctReg largeReg
    gcongr
  refine ⟨C, by unfold C; positivity, fun φ => ?_⟩
  by_cases hz : φ = 0
  · simp [hz]
  have hn := norm_pos_iff.mpr hz
  have hb := h (‖φ‖⁻¹ • φ) (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne'])
  rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_le_iff₀ hn,
    mul_comm ‖φ‖] at hb
  exact hb

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}

theorem Orbit.traceBound (O : Orbit P e) {j : ℕ} (hX : ∀ x ∈ X, x.lev = j) :
    TraceBound O.S.par.σ O.S.rg.hσ X := by
  let α := fluctuationStrength P.L e P.κ'
  apply traceBound_of_B2 P.κp.le (show 0 ≤ α from O.S.par.α0)
    (mul_nonneg P.kp.le (Real.rpow_nonneg (show 0 ≤ α from O.S.par.α0) (-(↑(1:ℕ):ℝ)/2)))
  intro φ
  exact (pow_one _).symm.trans_le ((O.local_est 0).pointwiseFluctuation X j hX φ 1 (by decide))

theorem TraceBound.trace {l : Blk} (B : TraceBound σ hσ X)
    (x : X) (a : {a // a ∈ mi 2}) (u : E3 → E3) (hu : Continuous u)
    (he : ∀ y ∈ cb l, u y ∈ cube x.val.pos) :
    SmoothBounded (volume.restrict (cb l)) (fun φ : Field σ hσ X => fun y =>
      (fieldTrace φ x a (u y) : ℂ)) := by
  obtain ⟨C,hC,hb⟩ := B
  apply SmoothBounded.linear hC
  · intro φ
    exact ((Complex.continuous_ofReal.comp_continuousOn
      (((fieldHasTraces φ).1 x a).1.comp hu.continuousOn he)).aestronglyMeasurable (cb_meas l))
  · intro φ ψ
    filter_upwards [ae_restrict_mem (cb_meas l)] with y hy
    simp only [Pi.add_apply,trace_sum φ ψ x a (he y hy), Complex.ofReal_add]
  · intro c φ
    filter_upwards [ae_restrict_mem (cb_meas l)] with y hy
    simp only [Pi.smul_apply,trace_scale c φ x a (he y hy), Complex.ofReal_mul,Complex.real_smul]
  · intro φ
    filter_upwards [ae_restrict_mem (cb_meas l)] with y hy
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (trace_le_direction φ x a (he y hy)).trans (hb φ)

end
end ConformalPhi4.BMS
