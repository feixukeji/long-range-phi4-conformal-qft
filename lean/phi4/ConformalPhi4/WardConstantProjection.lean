import ConformalPhi4.WardConstantFormula

/-! The first row on any mark anchored at the central block. Reflection
symmetry is not required. The scalar used for both norms is the same. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
variable {v : A.V Δ₀} (hv : RealData v.val)
  (H : A.Critical g m) (hr : A.WickReady) (hm : ModeReady P ε) (hL : (4096:ℝ)^9 ≤ P.L)
  (E : Operators A g m C B k Δ₀)

include hv in
lemma scalar_term (o : Output g m k v) :
    let W := Volume.constantTerm A g m k (Volume.values (A.representative v))
    W = A.scalarMap g m k v • A.imageMode g m k .scalar := by
  intro W
  have hc : A.raw g m k v • A.imageMode g m k .scalar =
      A.scalarMap g m k v • A.imageMode g m k .scalar := coord_smul (scalar_real g m k hv) _
  refine Eq.trans ?_ hc
  funext Z φ
  by_cases hz : IsPoly P.L 1 Z
  · have h₁ := congrFun (Volume.constant_sum o.line (rep_support v) (rep_anchor v) Z hz) φ
    have h₂ := congrFun (o.line.bare_eq_principal (rep_support v) (rep_anchor v) hz) φ
    simp only [Pi.sub_apply,piece,sum_sub_distrib] at h₁
    rw [h₂] at h₁
    unfold principalMap at h₁
    have h₃ := sub_right_inj.mp h₁
    have h₄ := scalar_piece P.odd P.L180 ε A.J.D.cov A.J.M.P (A.input g m k).g
      (A.input g m k).m (A.representative v) Z φ
    refine h₃.trans (h₄.symm.trans ?_)
    simp only [imageMode,scaledMode,Mode.degree,pow_zero,one_smul,raw]
  · have hn : Z ≠ {up (L := P.L) Δ₀} := by
      intro he; subst Z; exact hz (Wick.single_poly P.L rfl)
    simp [W,Volume.constantTerm,hz,imageMode,scaledMode,liftMode,base,hn]

def constantRate (P : Plan N) (γ : ℝ) :=
  Volume.projectionPrice P.G P.K₀ * (P.L:ℝ)^(-γ)

lemma constantRate_pos (P : Plan N) (γ : ℝ) : 0 < constantRate P γ :=
  mul_pos (Volume.projectionPrice_pos _ P.kp) (Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _)

set_option maxHeartbeats 3500000 in
include H hv hm hL E in
theorem Critical.constant_bound {r : A.V Δ₀} (he : r.val = A.Pure Δ₀ (A.preWeight g m k))
    {γ : ℝ} (hγ : γ = scalingDimension ε ∨
      Anchored.even v = v ∧ γ = 2 * scalingDimension ε) :
    let z := centerMain E v - A.scalarMap g m k v • r
    Anchored.size z ≤ constantRate P γ * Anchored.size v ∧
    A.combined z ≤ 2 * constantRate P γ * A.combined v := by
  intro z
  obtain ⟨o,_,ho⟩ := E.realize v
  have hs : (Volume.cover P.L {Δ₀}).card ≤ 8 := by simp [Volume.cover]
  obtain ⟨hf,ht⟩ := Volume.projection_at hL hm.1.1 hm.1.2 A g m H k _ _ (marked_input v) hs
    Δ₀ (mem_singleton_self _) o.K o.line o.bulk γ (by
      rcases hγ with h|⟨h,hγ⟩
      · exact Or.inl h
      refine Or.inr ⟨?_,hγ⟩
      have he' : Volume.values (A.representative v) = v.val := rep_eq v
      rw [he']
      intro X φ
      rw [one_mul,← Anchored.flip_val,(Anchored.even_iff _).mp h])
  let F := o.line.bare - Volume.constantTerm A g m k (Volume.values (A.representative v))
  have heq : z.val = toFineLayer P.L F := by
    unfold z F
    rw [Submodule.coe_sub,Submodule.coe_smul_of_tower,main_val E ho,map_sub,
      scalar_term hv o,map_smul,image_scalar,he]
  refine ⟨?_,transfer_cost v z F heq (constantRate_pos P γ).le hf ht hm⟩
  have hu := (Anchored.spec z).regular
  rw [heq] at hu
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (constantRate_pos P γ).le (apply_nonneg _ _))).mp
  rw [Anchored.size_eq,heq,rename_apply,
    relabelRemainder_globalFieldNorm P.odd.pos _ _ _ (rename_smooth P.odd hu),
    ENNReal.ofReal_mul (constantRate_pos P γ).le,rep_size]
  exact hf

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
