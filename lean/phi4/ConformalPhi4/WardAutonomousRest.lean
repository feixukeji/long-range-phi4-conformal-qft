import ConformalPhi4.WardRemainderRate

/-! §3, Lemma 3.1. Uniform remainder estimate with the vacuum omitted from the principal term. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε p : ℝ}

def RestBound (D : DCutoff) (P : Plan N) (p ε C : ℝ) : Prop :=
  ∀ (A : D.Dynamics P ε) (g m : ℝ), A.Critical g m → ∀ (k : ℕ) (y : Blk) (w K : Family A)
    (T : StepLine A.J.M P.odd (A.input g m k) K w y),
    (fun X => (K X).toFun) = A.bulkInput g m k →
    SupportedOnPolymers P.L 0 (fun X => w X) → (∀ X, y ∉ X → ∀ φ, w X φ = 0) →
    fieldSize A 0 w ≠ ⊤ → starSize A 0 w ≠ ⊤ → ∀ q ≤ p,
      globalFieldNorm P.L 1 q A.S.rg.h P.κ (T.marked - T.bare) ≤
        ENNReal.ofReal (C * ε^(1/4:ℝ)) * fieldSize A 0 w ∧
      globalZeroNorm P.L 1 q A.S.rg.t (T.marked - T.bare) ≤
        ENNReal.ofReal (C * ε) * (starSize A 0 w +
          ENNReal.ofReal (P.starCost * ε^(9/4:ℝ)) * fieldSize A 0 w)

set_option maxHeartbeats 2200000 in
theorem rest_bound (D : DCutoff) (hp : P.atWeight p) (hq : P.atWeight (p+4)) :
    ∃ C > 0, ∀ᶠ ε in 𝓝[>] 0, D.RestBound P p ε C := by
  obtain ⟨CL,hCL,cL,hcL,es,hes,er,her,e₁,he₁,h₁⟩ := hp
  obtain ⟨B,hB,b,hb,t₀,_,r,_,e₂,he₂,h₂⟩ := hq
  have hE : 0 < er := by linarith
  obtain ⟨R,hR,hgate⟩ := choose_gate P hB hb hCL hcL hes hE
  let W := StepLine.restPrice P.K₀ CL es er B
  let C := W*R*(1+P.K₀)
  have h₀ := P.kp
  have hW : 0 < W := by unfold W StepLine.restPrice StepLine.extractPrice; positivity
  have hC : 0 < C := by unfold C; positivity
  have hA := P.Ap
  refine ⟨C,hC,?_⟩
  filter_upwards [hgate,eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds he₁),
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds he₂),
    eventually_power_le P.A one_pos (by norm_num : (0:ℝ)<1)] with ε hG hε₁ hε₂ he'
  have he : P.A*ε ≤ 1 := by simpa using he'
  intro A g m H k y w K T hK hw hy hf hz q hq
  have hε := A.S.small.range.1
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have hle : ε ≤ ε^(1/4:ℝ) := (Real.rpow_one ε).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hε hε' (by norm_num))
  obtain ⟨L₁,S₁⟩ := h₁ ε ⟨hε,hε₁⟩ _ A.S.range A.J.D A.J.M
  obtain ⟨L₂,S₂⟩ := h₂ ε ⟨hε,hε₂⟩ _ A.S.range A.J.D A.J.M
  have hs : SupportedOnPolymers P.L 0 (fun X => K X) := by
    rw [hK]; exact stepInputK_supported _ (H.adm k).support
  have hi := H.input_bounds he k
  rw [← hK] at hi
  have hKf := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) hi.1
  have hKz := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) hi.2
  have hh : 0 < A.S.rg.h := mul_pos P.cp (Real.rpow_pos_of_pos A.S.pos _)
  have Hstep (d : ℝ) (hd : 0 < d) (hd' : d ≤ 1/2)
      (hv : 3*(CL*(D.center P.L ε)^2) ≤ 2*d*Real.log 2) :=
    T.remainder L₁ S₁ L₂ S₂ P.κp.le A.alpha_nonneg P.kp A.S.pos hh
      (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num) (H.adm k) (H.couplings he k)
      hCL hes hE hB hb hs hw hy hd hd' hv hKf hKz hf hz
  obtain ⟨af,az⟩ := H.rates he k hK w hB
  have gates := hG _ A.S.range
  obtain ⟨df,df',vf,rf,_,uf,uf'⟩ := gates _ ⟨hle,le_rfl⟩ _
    (af.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (Real.rpow_nonneg hε.le _))))
  obtain ⟨dz,dz',vz,_,rz,uz,uz'⟩ := gates _ ⟨le_rfl,hle⟩ _
    (az.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le)))
  have hF := (Hstep _ df df' vf).1 uf uf' rf
  have hZ := (Hstep _ dz dz' vz).2 uz uz' rz
  constructor
  · refine (polymerNorm_weight_mono (L := P.L) (i := 1) hq
      (fun X => fieldNorm A.S.rg.h P.κ ((T.marked-T.bare) X))).trans (hF.trans ?_)
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    change W*(R*ε^(1/4:ℝ)) ≤ _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right h₀.le)) (by positivity)
  · refine (polymerNorm_weight_mono (L := P.L) (i := 1) hq
      (fun X => zeroFieldNorm A.S.rg.t ((T.marked-T.bare) X))).trans (hZ.trans ?_)
    have h' : W*(R*ε)*P.K₀ ≤ C*ε := by
      rw [show W*(R*ε)*P.K₀ = W*R*P.K₀*ε by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left zero_le_one) (by positivity)) hε.le
    rw [← mul_assoc,← ENNReal.ofReal_mul (show 0 ≤ W*(R*ε) by positivity)]
    exact mul_le_mul (ENNReal.ofReal_le_ofReal h') (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal A.S.ratio) zero_le)) zero_le zero_le

/-- One common parameter choice for the marked map, its remainder, all initial couplings
and all finite volume laws. -/
theorem remainderFamily_of_BMS (H : BMSEstimates) (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ) (L₀ : ℕ), 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ P.atWeight 10 ∧ P.atWeight (10+4) ∧
        ∃ C > (0:ℝ), ∃ B > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioc 0 ε₀,
          P.A*ε ≤ 1 ∧ D.MarkedBound P 10 ε C ∧ D.RestBound P 10 ε B ∧
          ∃ (A : D.Dynamics P ε) (g₁ g₂ : ℝ) (μc : ℝ → ℝ),
            0 < g₁ ∧ g₁ < g₂ ∧ ∀ g ∈ Ioo g₁ g₂, A.Critical g (μc g) ∧
              ∀ n m q, ∃! ν, D.IsCut (scalingDimension ε) g (μc g) L n m q ν := by
  obtain ⟨ρ,N,L₀,h₀,h⟩ := markedFamily_of_BMS H hD
  refine ⟨ρ,N,L₀,h₀,fun L hL ho => ?_⟩
  obtain ⟨P,hP,hp,hq,C,hC,e,he,hc⟩ := h L hL ho
  obtain ⟨B,hB,hb⟩ := D.rest_bound hp hq
  obtain ⟨b,hb',ha⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hb
  refine ⟨P,hP,hp,hq,C,hC,B,hB,min e b,lt_min he hb',fun ε hε => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hε.2
  have ht := hc ε ⟨hε.1,h₁⟩
  exact ⟨ht.1,ht.2.1,ha ⟨hε.1,h₂⟩,ht.2.2⟩

end
end ConformalPhi4.Flow.FC.DCutoff
