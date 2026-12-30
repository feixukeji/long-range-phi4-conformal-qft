import ConformalPhi4.UV.Bulk.Spare
import ConformalPhi4.UV.Bulk.Vanishing

/-! R' 的大聚合物部分等于 K'。两端各自的额外权足以去掉截断。
保留完整 Sobolev 场空间和任意混合方向。 -/
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open DCutoff BMS Tiling
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

lemma diff_bound {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
    {f g : BMS.Field σ hσ X → ℂ} (hf : Regular f) (hg : Regular g) (h κ t : ℝ) :
    fieldNorm h κ (f-g) ≤ fieldNorm h κ f + fieldNorm h κ g ∧
    zeroFieldNorm t (f-g) ≤ zeroFieldNorm t f + zeroFieldNorm t g := by
  obtain ⟨F,rfl⟩ := hf
  obtain ⟨G,rfl⟩ := hg
  have he : F.toFun - G.toFun = (F.add (G.smul (-1:ℂ))).toFun := by
    funext φ
    change F φ - G φ = F φ + (-1:ℂ) • G φ
    rw [neg_one_smul,sub_eq_add_neg]
  rw [he]
  constructor
  · refine (fieldNorm_add_le _ _ _ _).trans (add_le_add le_rfl ?_)
    simpa using fieldNorm_smul_le h κ (-1:ℂ) G
  · refine (fieldJet_add_le _ _ _ _).trans (add_le_add le_rfl ?_)
    simpa only [norm_neg,norm_one,ENNReal.ofReal_one,one_mul] using! fieldJet_smul_le (-1:ℂ) G t 0

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {O : Orbit P ε} {J : O.S.rg.Shell}

abbrev rem (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) := (J.out (O.u k)).R

def localRem (O : Orbit P ε) (J : O.S.rg.Shell) :=
  LocalSmall P.L (fun k X => fieldNorm O.S.rg.h P.κ
    (rem O (O.J k) k X - rem O J k X)) ∧
  LocalSmall P.L (fun k X => zeroFieldNorm O.S.rg.t
    (rem O (O.J k) k X - rem O J k X))

theorem rem_eq (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) {X : Finset Blk}
    (hx : 2 < X.card) : rem O J k X = output O J k X := by
  funext φ
  simp [rem,RG.Shell.out,RG.Shell.step,concreteStep,localQ,tX_empty hx,output]
  rfl

def SpareAt (O : Orbit P ε) :=
  ∀ (J : O.S.rg.Shell) (_ : bounded O J) (k : ℕ),
    globalFieldNorm P.L 1 10 O.S.rg.h P.κ (output O J k) ≤ ENNReal.ofReal 1 ∧
    globalZeroNorm P.L 1 10 O.S.rg.t (output O J k) ≤ ENNReal.ofReal 1

theorem localRem.limit (h : localRem O J) (hs : SpareAt O)
    (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump) :
    Tendsto (fun k => ‖(O.J k).flow.U (O.u k) - J.flow.U (O.u k)‖) atTop (𝓝 0) := by
  let f := fun (I : O.S.rg.Shell) k X => fieldNorm O.S.rg.h P.κ (output O I k X)
  let z := fun (I : O.S.rg.Shell) k X => zeroFieldNorm O.S.rg.t (output O I k X)
  have hu : ∀ᶠ k : ℕ in atTop,
      polymerNorm P.L 1 10 (f (O.J k) k + f J k) ≤ ENNReal.ofReal 2 ∧
      polymerNorm P.L 1 10 (z (O.J k) k + z J k) ≤ ENNReal.ofReal 2 := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hd := hj.covariance hg hk.ne'
    obtain ⟨a,b⟩ := hs (O.J k) ⟨_,hd.C_le true⟩ k
    obtain ⟨c,d⟩ := hs J ⟨_,hd.C_le false⟩ k
    have he : ENNReal.ofReal 1 + ENNReal.ofReal 1 = ENNReal.ofReal 2 := by
      rw [← ENNReal.ofReal_add zero_le_one zero_le_one,one_add_one_eq_two]
    exact ⟨(polymerNorm_add_le _ _ _ _ _).trans ((add_le_add a c).trans_eq he),
      (polymerNorm_add_le _ _ _ _ _).trans ((add_le_add b d).trans_eq he)⟩
  have hv (k : ℕ) (X : Finset Blk) (hx : IsPoly P.L 1 X) (hb : 2 < X.card) :=
    diff_bound (((O.J k).rem_out (O.adm k)).regular X hx)
      ((J.rem_out (O.adm k)).regular X hx) O.S.rg.h P.κ O.S.rg.t
  have hf := h.1.small (hu.mono fun _ h => h.1) (fun k X hx hb => by
    unfold f; rw [Pi.add_apply,← rem_eq _ _ _ hb,← rem_eq _ _ _ hb]
    exact (hv k X hx hb).1)
  have hz := h.2.small (hu.mono fun _ h => h.2) (fun k X hx hb => by
    unfold z; rw [Pi.add_apply,← rem_eq _ _ _ hb,← rem_eq _ _ _ hb]
    exact (hv k X hx hb).2)
  rw [Metric.tendsto_nhds]
  intro δ hd
  filter_upwards [hf _ (half_pos hd),hz _ (half_pos hd)] with k h₁ h₂
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt ?_ (half_lt_self hd)
  apply (ENNReal.ofReal_le_ofReal_iff (half_pos hd).le).mp
  rw [Step.norm_sub _ _ (O.adm k)]
  have he : O.S.rg.E ≤ 1 := by
    rw [RG.E,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (pow_le_one₀ O.S.sm.range.1.le (O.S.sm.range.2.trans (by norm_num)))
  exact max_le ((mul_le_of_le_one_left zero_le he).trans h₁) h₂

end
end ConformalPhi4.Flow.FC.UV.Bulk
