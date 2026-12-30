import ConformalQFT.BridgeGas

/-! Reality under one integration. Only periodic inputs are tested:
the law of the fluctuation is supported on the fine periodic fields. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Slice bare pinnedExtract inNoise real_iter real_integral real_remainder)
open Reblock Extraction
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option Elab.async false

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
    (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point)

namespace End

lemma coef_real (X : Finset Blk) (i : Fin 6) :
    conj (stepRCoef P.L ε J.D.cov J.M.P (A.S.rg.input y) X i) =
      stepRCoef P.L ε J.D.cov J.M.P (A.S.rg.input y) X i := by
  let u := A.S.rg.input y
  let R := restrictSmooth A.S.rg.σ A.S.rg.hσ X
  have hr (φ) : conj (u.R X φ) = u.R X φ :=
    Complex.conj_eq_iff_im.mpr ((A.S.rg.rem_class y.2.2.1).real X φ)
  have hj (v : BMS.Field A.S.rg.σ A.S.rg.hσ X) (k : ℕ) :
      conj (iteratedDeriv k (fun t : ℝ => averagedR J.M.P R (u.R X) (t • v)) 0) =
        iteratedDeriv k (fun t : ℝ => averagedR J.M.P R (u.R X) (t • v)) 0 :=
    real_iter (fun t => real_integral fun ζ => hr _) _ _
  have hu := A.S.rg.real_input y
  have hg : conj u.g = u.g := Complex.conj_eq_iff_im.mpr hu.1
  have hm : conj u.m = u.m := Complex.conj_eq_iff_im.mpr hu.2.1
  change conj (stepRCoef P.L ε J.D.cov J.M.P u X i) = _
  unfold stepRCoef extractR
  apply real_remainder _ _ _ _ _ _ _ _ hg hm (hj _ _) (hj _ _) (hj _ _)
  intro j
  dsimp only
  rw [map_div₀,map_sub,map_sub,hj,hj,hj,map_ofNat]

lemma zero_real (W : Finset Blk) (l : Blk) :
    conj (stepF₀ P.L ε J.D.cov J.M.P (A.S.rg.input y) W l) =
      stepF₀ P.L ε J.D.cov J.M.P (A.S.rg.input y) W l := by
  have hg := Complex.conj_eq_iff_im.mpr (A.S.rg.real_input y).1
  simp [stepF₀,extractF₀,wickConstant,hg,coef_real A J y,map_ofNat]

lemma field_real (W : Finset Blk) (l : Blk) (φ : BMS.Field 6 (by decide) {l}) :
    conj (stepF₁ P.L ε J.D.cov J.M.P (A.S.rg.input y) W l φ) =
      stepF₁ P.L ε J.D.cov J.M.P (A.S.rg.input y) W l φ := by
  have hg := Complex.conj_eq_iff_im.mpr (A.S.rg.real_input y).1
  have hh := zero_real A J y W l
  unfold stepF₀ at hh
  unfold stepF₁ extractF₁
  rw [map_sub,map_add,hh]
  refine congrArg (· - _) (congrArg₂ (· + ·) ?_ ?_)
  · unfold extractQ
    rw [map_mul]
    simp only [map_pow,map_mul,hg,Complex.conj_ofReal]
    exact congrArg (_ * ·) (real_integral fun x => by simp [map_ofNat])
  unfold localExtractR
  rw [map_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun x _ => real_integral fun z => ?_
  simp [extractionPolynomial,coef_real A J y]

end End

theorem update_real {a : ℕ} [NeZero a] [NeZero P.L] {γ : Measure Sm}
    (law : Periodic J.D.Γ ((a:ℝ)*P.L) γ) {U : Activities (a*P.L)} (hu : RealOn U) :
    RealOn (update A J y γ U) := by
  intro X φ hφ
  let s := portion A J y a φ
  let k := inNoise (L := P.L) ε φ U
  have hv (x) : conj (s.v x) = s.v x := Complex.conj_ofReal _
  have hp (x ζ) : conj (s.p x ζ) = s.p x ζ := by
    simp only [s,portion,onSite,map_sub,bare,Complex.conj_ofReal]
  have hf (W i) : conj (s.factor W i) = s.factor W i := by
    simp only [Slice.factor,← Complex.exp_conj,map_add]
    simp only [s,portion,pinnedExtract,End.zero_real A J y,End.field_real A J y]
  have he (i) : conj (s.vac i) = s.vac i := by
    simp only [Slice.vac,map_prod,← Complex.exp_conj]
    simp only [s,portion,pinnedExtract,End.zero_real A J y]
  have hgroup (i) : conj (s.grouped i) = s.grouped i := by
    simp only [Slice.grouped,Extraction.wt,map_prod,hv]
  have hs (Y) : conj (s.integrated γ k Y) = s.integrated γ k Y := by
    unfold Slice.integrated 𝒮 Extraction.act
    rw [map_sum]
    refine sum_congr rfl fun C _ => ?_
    rw [wgt]
    split
    · rw [map_mul,← integral_conj]
      refine congrArg₂ (· * ·) (integral_congr_ae ?_) ?_
      · filter_upwards [law.2.2.2.2] with ζ hz
        have hk (T) : conj (k T ζ) = k T ζ :=
          hu T _ (Volume.down_add_periodic (P := P) hφ (by rwa [Nat.cast_mul]) ε)
        simp only [Pi.mul_apply,Finset.prod_apply,map_mul,map_prod,hk,hp]
      simp only [Extraction.wt,map_prod,hv]
    exact map_zero _
  change conj (s.output γ k X) = s.output γ k X
  simp only [Slice.output,extr,Extraction.act,term,newW,Kt,Jp,Extraction.wt,
    apply_ite (conj : ℂ → ℂ),map_mul,map_sum,map_prod,map_sub,map_inv₀,map_one,map_zero,
    he,hgroup,hf,hs]

end
end ConformalQFT.Lattice.Bridge
