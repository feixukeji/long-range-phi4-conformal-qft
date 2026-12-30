import ConformalPhi4.WardProjectionSum
import ConformalPhi4.WardOperatorFamily

/-! Lemma 3.3, constant row and the even improvement, in the volume interface. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 900000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {n : ℕ} {k K : Family A} {y : Blk} {B : Finset Blk}

def projectionPrice (G K : ℝ) := (Projection.loss G).toReal * (1+K)

lemma projectionPrice_pos (G : ℝ) {K : ℝ} (hk : 0 < K) : 0 < projectionPrice G K :=
  mul_pos (ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le (Projection.loss_one G)))
    (Projection.loss_fin G)) (by positivity)

lemma rate_le (P : Plan N) {j : ℕ} {γ ε : ℝ} (he : γ = j*scalingDimension ε) :
    let a := Projection.factor j P.L ε P.G
    let b := ENNReal.ofReal (projectionPrice P.G P.K₀ * (P.L:ℝ)^(-γ))
    a ≤ b ∧ a * ENNReal.ofReal P.K₀ ≤ b := by
  have hl := zero_lt_one.trans P.L1
  have hK := P.kp
  have hpow : ((P.L:ℝ)^(-scalingDimension ε))^j = (P.L:ℝ)^(-γ) := by
    rw [← Real.rpow_mul_natCast hl.le,he]; congr 1; ring
  simp only [Projection.factor,hpow,projectionPrice,ENNReal.ofReal_mul (by positivity :
    0 ≤ (Projection.loss P.G).toReal * (1+P.K₀)),ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Projection.loss_fin P.G)]
  constructor
  · exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right zero_le (ENNReal.one_le_ofReal.mpr (by linarith))) zero_le
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)) zero_le) zero_le

def vacuumBudget (P : Plan N) := (6*N.K₁^2 + P.A*N.K₁)*P.A

lemma vacuum_small (P : Plan N) : ∀ᶠ ε in 𝓝[>] 0,
    P.A*ε ≤ 1 ∧ vacuumBudget P*ε ≤ Real.log 2 := by
  filter_upwards [eventually_power_le P.A one_pos (by norm_num : (0:ℝ)<1),
    eventually_power_le (vacuumBudget P) (Real.log_pos (by norm_num : (1:ℝ)<2))
      (by norm_num : (0:ℝ)<1)] with ε ha he
  exact ⟨by simpa using ha,by simpa using he⟩

lemma vacuum_bound (H : A.Critical g m) (he : P.A*ε ≤ 1)
    (hb : vacuumBudget P*ε ≤ Real.log 2) (n : ℕ) :
    ‖Projection.densityZero (A.input g m n).g (A.input g m n).m (ctAt P.L ε A.J.D.cov)‖ ≤
      Real.log 2 := by
  have hdim : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  have ht : |ctAt P.L ε A.J.D.cov| ≤ N.K₁ := by
    rw [ctAt,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
      P.L1.le (by linarith))).trans A.J.cp_bound
  have hp := P.Ap
  have hk := N.kp
  refine (Projection.density_bound (H.couplings he n) hp A.S.pos (A.S.range.2.trans he) ht).trans ?_
  unfold vacuumBudget at hb
  rw [mul_assoc] at hb
  exact (mul_le_mul_of_nonneg_left A.S.range.2 (by positivity)).trans hb

theorem projection_at (hl : (4096:ℝ)^9 ≤ P.L) (he : P.A*ε ≤ 1)
    (hv : vacuumBudget P*ε ≤ Real.log 2) :
    ProjectionEstimate D P ε (projectionPrice P.G P.K₀) P.starCost := by
  intro A g m H n B k hk _ y hy K T _ h z v γ hγ
  have hf := hk.2.2.1
  have ht := hk.2.2.2
  have hy' : ∀ X, y ∉ X → ∀ φ, k X φ = 0 := fun X hx => hk.2.1.2.1 _ (fun h => hx (h hy))
  have hh : 0 < A.S.rg.h := A.radius_pos
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  obtain ⟨j,hj,hj'⟩ : ∃ j : ℕ, γ = j * scalingDimension ε ∧
      (j = 1 ∨ j = 2 ∧ ∀ X φ, k X (-φ) = k X φ) := by
    rcases hγ with h|⟨h,h'⟩
    · exact ⟨1,by simpa using h,.inl rfl⟩
    · exact ⟨2,by simpa using h',.inr ⟨rfl,fun X φ => (h X φ).trans (one_mul _)⟩⟩
  have h₁ := constant_sum T hk.2.1.1 hy'
  obtain ⟨hf',ht'⟩ := Projection.sum_pieces A.local_est P.κp.le hh A.S.pos hd P.odd
    ((by decide : 32 ≤ 180).trans P.L180) A.S.small.range.2 A.alpha_nonneg (H.couplings he n)
    (vacuum_bound H he hv n) k hf ht hj' hl A.S.small.range.1.le h₁
  obtain ⟨ha,hb⟩ := rate_le P hj
  exact ⟨hf'.trans (mul_le_mul_of_nonneg_right ha zero_le),
    ht'.trans (mul_le_mul hb (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal A.S.ratio) zero_le)) zero_le zero_le)⟩

/-- The same coefficient is used for both nine-derivative norms. -/
theorem projection_estimate (D : DCutoff) (hl : (4096:ℝ)^9 ≤ P.L) :
    ∃ C > 0, ∀ᶠ ε in 𝓝[>] 0, ProjectionEstimate D P ε (projectionPrice P.G P.K₀) C := by
  have hL := zero_lt_one.trans P.L1
  have hc := P.cp
  have hn := N.hi_pos
  exact ⟨P.starCost,by unfold Plan.starCost; positivity,
    (vacuum_small P).mono fun _ h => projection_at hl h.1 h.2⟩

end
end ConformalPhi4.Volume
