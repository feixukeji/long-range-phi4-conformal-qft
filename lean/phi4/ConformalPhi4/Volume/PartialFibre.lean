import ConformalPhi4.Volume.StepJets

/-! For a marked estimate one must charge the uncovered tilde potential
once per coarse block, regardless of the number of uncovered children. -/
open MeasureTheory Finset
open scoped ENNReal Pointwise
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS JetN Classical

variable {a L σ : ℕ} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε}

theorem partial_potential (ho : Odd L) (hσ : 2 ≤ σ)
    {Z Y : Finset Blk} (hz : ∀ z ∈ Z, z.lev = 0+1) (hy : Y ⊆ kids L Z)
    (φ : Sm) (e : ℝ) (C : Cov) (g m : ℝ) :
    (∑ x ∈ Y, potential Set.univ g m (ctAt L e C)
      (restrictSmooth σ hσ {x} (down L e φ))) =
      potential (scaledRegion L Y) (((L:ℝ)^e : ℝ)* (g:ℂ))
        (((L:ℝ)^((3+e)/2) : ℝ) * (m:ℂ)) (C.Cp 0) (restrictSmooth σ hσ Z φ) := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  let f := fun y : E3 => wc ((L:ℝ)^e*g) ((L:ℝ)^((3+e)/2)*m) (C.Cp 0) ((φ:E3 → ℝ) y)
  have hf : Continuous f := by unfold f wc; have := sm_cont φ; fun_prop
  have he (y : E3) : wc g m (ctAt L e C) ((down L e φ:E3 → ℝ) y) =
      ((L:ℝ)^3)⁻¹ * f ((L:ℝ)⁻¹ • y) := by
    rw [down,scl_apply,ctAt,wc_scale ho.pos]
    rw [show 3-4*scalingDimension e = e by unfold scalingDimension; ring,
        show 3-2*scalingDimension e = (3+e)/2 by unfold scalingDimension; ring]
  have hscale (x : Blk) :
      (∫ y in cb x, wc g m (ctAt L e C) ((down L e φ:E3 → ℝ) y)) =
        ∫ y in (L:ℝ)⁻¹ • cb x, f y := by
    simp_rw [he]
    rw [integral_const_mul, Measure.setIntegral_comp_smul_of_pos (volume : Measure E3)
      f _ (inv_pos.mpr hp)]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul, inv_pow, inv_inv]
    rw [inv_mul_cancel_left₀ (by positivity)]
  simp only [potential_wc,hscale,← Complex.ofReal_sum]
  rw [scaled_integral ho hz hy f hf,Complex.ofReal_sum,potential]
  rw [← sum_coe_sort Z (fun l => ((∫ y in scaledRegion L Y ∩ cb l, f y : ℝ) : ℂ))]
  refine sum_congr rfl fun l _ => ?_
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun ((scaled_meas ho.pos Y).inter (cb_meas _)) fun y hy => ?_
  have ht := trace_restrictSmooth (hσ := hσ) φ l (zeroIndex 2) (cb_sub_cube hy.2)
  rw [show pa (zeroIndex 2).val φ = φ from pa_zero _] at ht
  dsimp only [f,wc]
  rw [ht]
  unfold wick4 wick2
  push_cast
  ring

variable [NeZero a] [NeZero P.L]

theorem uncovered_jet (h : A.Critical g m) (he : P.A*ε ≤ 1) (n : ℕ)
    {X : Finset (Site a)} {φ f : Sm} (hp : φ ∈ periodicSet a) (hf : Direction A.S.rg.h X f)
    (I : Finset (Site (a*P.L))) (hi : ∀ x ∈ I, parent a P.L x ∈ X) :
    let F := fun t : ℝ => Extraction.wt (actual a A g m n (φ+t • f)).v I
    ContDiff ℝ 9 F ∧ Jn 9 F 0 ≤ 2^X.card := by
  intro F
  let Z := X.image (upper rep)
  let Y := I.image (lower P.L rep)
  let S := scaledRegion P.L Y
  have hz : ∀ z ∈ Z, z.lev = 0+1 := upper_level _ _
  have hy : Y ⊆ kids P.L Z := by
    intro y hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    rw [mem_kids P.odd hz,up_lower]
    exact mem_image_of_mem _ (hi x hx)
  have hs : S ⊆ blockRegion Z := by
    rw [← scaled_kids P.odd hz]
    exact Set.iUnion₂_mono' fun y hY => ⟨y,hy hY,Set.Subset.refl _⟩
  let V := potential (X := Z) (hσ := A.S.rg.hσ) S
    (((P.L:ℝ)^ε : ℝ)*(A.input g m n).g) (((P.L:ℝ)^((3+ε)/2) : ℝ)*(A.input g m n).m) (A.J.D.cov.Cp 0)
  let R := restrictSmooth A.S.rg.σ A.S.rg.hσ Z
  have hV : StablePotential A.S.rg.h A.S.rg.t (D.center P.L ε) S V :=
    (A.local_est.stability Z 1 hz S (scaled_meas P.odd.pos _) hs _ _ (h.couplings he n)).2.2
  have hv : ContDiff ℝ 9 V :=
    (A.trace_bound hz).potential_smooth (scaled_meas P.odd.pos _) _ _ _
  have hd : directionNorm _ _ _ (R f) ≤ A.S.rg.h := by
    refine directionNorm_restrict_le f (h_pos A).le ?_
    intro x hx
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
    exact hf.2 (rep i) (by rwa [reduce_rep])
  have hF : F = fun t => Complex.exp (-V (R φ + t • R f)) := by
    funext t
    have hq := partial_potential P.odd A.S.rg.hσ hz hy (φ+t • f) ε A.J.D.cov
      (quartic A g m n) (massTerm A g m n)
    rw [quartic_eq,massTerm_eq] at hq
    rw [← map_smul,← map_add]
    change _ = Complex.exp (-potential _ _ _ _ _)
    rw [← hq,← sum_neg_distrib,Complex.exp_sum,prod_image (lower_inj reduce_rep).injOn]
    refine prod_congr rfl fun i _ => ?_
    rw [← actual_blockV A g m n (hf.line hp t),Slice.blockV,residue_lower reduce_rep]
  rw [hF]
  refine ⟨(hv.neg.cexp).comp (contDiff_const.add (contDiff_id.smul contDiff_const)),?_⟩
  have hj := (diagonalJet_le_activityJet _ (h_pos A) hv.neg.cexp (R φ) _ hd
    (n := 9) le_rfl).trans (stableJet hV _)
  have hnon : 0 ≤ quarticOn S (R φ) :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have hq := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg A.S.pos.le (by norm_num : (0:ℝ) ≤ 4))) hnon)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hj.trans (ENNReal.ofReal_le_ofReal
    ((mul_le_of_le_one_right (by positivity) hq).trans (pow_le_pow_right₀ one_le_two card_image_le))))

end
end ConformalPhi4.Volume
