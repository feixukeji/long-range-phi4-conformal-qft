import ConformalPhi4.WardOddRows
import ConformalPhi4.WardProjectionFamily

/-! Autonomous specialization of the two odd projections. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 900000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {n : ℕ} {k K : Family A} {y : Blk} {B : Finset Blk}
open BMS.Spatial

def oddPrice (c G K : ℝ) :=
  projectionPrice G K * 2025 * (Projection.oddCharge c G).toReal

def oddExponent (full : Bool) (d : ℝ) := if full then 3*d else d+1

theorem oddPrice_pos {c G K : ℝ} (hK : 0 < K) : 0 < oddPrice c G K :=
  mul_pos (mul_pos (projectionPrice_pos G hK) (by norm_num))
    (ENNReal.toReal_pos (zero_lt_one.trans_le le_self_add).ne' (Projection.oddCharge_fin c G))

lemma oddPrice_bounds (P : Plan N) (full : Bool) (e : ℝ) :
    let a := Projection.oddFactor P.L e P.c P.G full
    let b := ENNReal.ofReal (oddPrice P.c P.G P.K₀ * (P.L:ℝ)^(-oddExponent full (scalingDimension e)))
    a ≤ b ∧ a * ENNReal.ofReal P.K₀ ≤ b := by
  let u := (P.L:ℝ)^(-oddExponent full (scalingDimension e))
  have hu : 0 ≤ u := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hk := P.kp
  have hg : gain full P.L (scalingDimension e) ≤ 2025*u := by
    unfold u gain oddExponent
    split
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h₁ : 0 ≤ (Projection.loss P.G).toReal := ENNReal.toReal_nonneg
  have h₂ : 0 ≤ (Projection.oddCharge P.c P.G).toReal := ENNReal.toReal_nonneg
  have H : ENNReal.ofReal (oddPrice P.c P.G P.K₀ * u) =
      Projection.loss P.G * ENNReal.ofReal (2025*u) * Projection.oddCharge P.c P.G *
        ENNReal.ofReal (1+P.K₀) := by
    rw [oddPrice,projectionPrice,show (Projection.loss P.G).toReal * (1+P.K₀) * 2025 *
        (Projection.oddCharge P.c P.G).toReal * u = (Projection.loss P.G).toReal *
        (2025*u) * (Projection.oddCharge P.c P.G).toReal * (1+P.K₀) by ring,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul h₁,ENNReal.ofReal_toReal (Projection.loss_fin _),
      ENNReal.ofReal_toReal (Projection.oddCharge_fin _ _)]
  intro a b
  have h : a ≤ Projection.loss P.G * ENNReal.ofReal (2025*u) * Projection.oddCharge P.c P.G :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hg) zero_le) zero_le
  have hb : b = _ := H
  rw [hb]
  exact ⟨h.trans (le_mul_of_one_le_right zero_le (ENNReal.one_le_ofReal.mpr (by linarith))),
    mul_le_mul h (ENNReal.ofReal_le_ofReal (by linarith)) zero_le zero_le⟩

def oddPart (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (k : Family A)
    (y : Blk) (z : E3) (hz : z ∈ cube y.pos) (full : Bool) : Data A :=
  let u := A.input g m n
  let a := Projection.oddPolynomial P.L ε A.J.D.cov A.J.M.P u.g u.m y z hz full k
  Projection.row P.odd ε A.J.D.cov u.g u.m y a

def OddEstimate (D : DCutoff) (P : Plan N) (ε K C : ℝ) : Prop :=
  ∀ (A : D.Dynamics P ε) (g m : ℝ), A.Critical g m → ∀ (n : ℕ)
    (B : Finset Blk) (k : Family A), Input A P.κ B k → Parity A (-1) (values k) →
    ∀ y ∈ B, ∀ z : E3, ∀ (hz : z ∈ cube y.pos) (full : Bool), Centered full P.L y →
    ∀ (Q : Family A) (T : StepLine A.J.M P.odd (A.input g m n) Q k y),
      let h := large A 0 0 P.κ (values k)
      let s := star A 0 0 (values k) + ENNReal.ofReal (C * ε^(9/4:ℝ)) * h
      let v := T.bare - oddPart A g m n k y z hz full
      let γ := oddExponent full (scalingDimension ε)
      large A 1 0 P.κ v ≤ ENNReal.ofReal (K * (P.L:ℝ)^(-γ)) * h ∧
      star A 1 0 v ≤ ENNReal.ofReal (K * (P.L:ℝ)^(-γ)) * s

theorem odd_at (hl : (4096:ℝ)^9 ≤ P.L) (he : P.A*ε ≤ 1)
    (hv : vacuumBudget P*ε ≤ Real.log 2) :
    OddEstimate D P ε (oddPrice P.c P.G P.K₀) P.starCost := by
  intro A g m H n B k hk hodd y hy z hz full hm Q T h s v γ
  have hy' : ∀ X, y ∉ X → ∀ φ, k X φ = 0 := fun X hx => hk.2.1.2.1 _ (fun h => hx (h hy))
  have ho (X) (φ) : k X (-φ) = -k X φ := (hodd X φ).trans (neg_one_mul _)
  obtain ⟨hf,ht⟩ := Projection.odd_rows A.local_est P.κp.le A.radius_pos A.S.pos P.odd
    A.S.small.range.2 A.alpha_nonneg (H.couplings he n) (vacuum_bound H he hv n)
    full P.cp A.S.small.range.1.le k hk.2.2.1 hk.2.2.2 ho hz hm hl T rfl rfl hk.2.1.1 hy'
  obtain ⟨ha,hb⟩ := oddPrice_bounds P full ε
  exact ⟨hf.trans (mul_le_mul_of_nonneg_right ha zero_le),
    ht.trans (mul_le_mul hb (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal A.S.ratio) zero_le)) zero_le zero_le)⟩

theorem odd_estimate (D : DCutoff) (hl : (4096:ℝ)^9 ≤ P.L) :
    ∃ C > 0, ∀ᶠ ε in 𝓝[>] 0, OddEstimate D P ε (oddPrice P.c P.G P.K₀) C := by
  have hL := zero_lt_one.trans P.L1
  have hc := P.cp
  have hn := N.hi_pos
  exact ⟨P.starCost,by unfold Plan.starCost; positivity,
    (vacuum_small P).mono fun _ h => odd_at hl h.1 h.2⟩

end
end ConformalPhi4.Volume
