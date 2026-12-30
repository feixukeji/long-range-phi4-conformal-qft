import ConformalPhi4.BMSOrbitData

/-! 规范层的一步恒等式。将新的二次活动度加回余项，在光滑场上得到实值 Kn。 -/
open MeasureTheory Finset
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Layers Classical
noncomputable section

variable {L i j σ : ℕ} {X : Finset Blk} {hσ : 2 ≤ σ}

theorem region_pair_layer (hl : ∀ x ∈ X, x.lev = i) (j : ℕ) :
    tX (X.image (blockAtLayer j)) = tX X := by
  ext z
  constructor
  · rintro ⟨a,ha,b,hb,h₁,h₂,h⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    refine ⟨x,hx,y,hy,h₁,h₂,fun p hp => ?_⟩
    exact (h _ (mem_image_of_mem _ hp)).imp (fun he => blockAtLayer_injOn hl j hp hx he)
      (fun he => blockAtLayer_injOn hl j hp hy he)
  · rintro ⟨x,hx,y,hy,h₁,h₂,h⟩
    refine ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,h₁,h₂,fun p hp => ?_⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact (h a ha).imp (congrArg _) (congrArg _)

theorem layer_potential (hl : ∀ x ∈ X, x.lev = i) (j : ℕ) (g m : ℂ) (c : ℝ)
    (φ : Field σ hσ X) :
    potential Set.univ g m c (layerFieldEquiv hl j φ) = potential Set.univ g m c φ := by
  unfold potential
  refine Fintype.sum_equiv (layerBlockEquiv hl j).symm _ _ fun y => ?_
  apply setIntegral_congr_fun (MeasurableSet.univ.inter (cb_meas _))
  intro z hz
  dsimp only
  rw [layerFieldEquiv_trace hl j φ y (zeroIndex 2) (cb_sub_cube hz.2)]

theorem layer_value (hl : ∀ x ∈ X, x.lev = i) (j : ℕ) (φ : Field σ hσ X) (z : E3) :
    fieldValue (layerFieldEquiv hl j φ) z = fieldValue φ z := by
  unfold fieldValue
  refine Fintype.sum_equiv (layerBlockEquiv hl j).symm _ _ fun y => ?_
  rw [show cb ((layerBlockEquiv hl j).symm y).val = cb y.val from rfl]
  by_cases hz : z ∈ cb y.val
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    exact layerFieldEquiv_trace hl j φ y (zeroIndex 2) (cb_sub_cube hz)
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]

theorem layer_localQ (hL : 0 < L) (hX : IsPoly L i X) (j : ℕ)
    (g : ℂ) (C : E3 → ℝ) (w : WeightedKernels) (φ : Field σ hσ X) :
    localQ L j g C w (layerFieldEquiv hX.2 j φ) = localQ L i g C w φ := by
  simp only [localQ, if_pos hX, if_pos (isPoly_blockAtLayer hL hX), region_pair_layer hX.2,
    layer_value hX.2]

theorem layer_input (hL : 0 < L) (hX : IsPoly L i X) (j : ℕ)
    (C : E3 → ℝ) (x : StepInput σ hσ) (φ : Sm) :
    stepInputK L j C {x with R := relabelRemainder L j i x.R} (X.image (blockAtLayer j))
      (restrictSmooth σ hσ _ φ) =
    stepInputK L i C x X (restrictSmooth σ hσ _ φ) := by
  have hY := isPoly_blockAtLayer (j := j) hL hX
  unfold stepInputK
  dsimp only
  rw [← layerFieldEquiv_restrictSmooth hX.2, layer_localQ hL hX, layer_potential hX.2,
    layerFieldEquiv_restrictSmooth]
  simp only [relabelRemainder, dif_pos hY, layerFieldEquiv_restrictSmooth]
  rw [image_blockAtLayer_image hX.2 j]

theorem step_add_back (L : ℕ) (hL : Odd L) (d : ℝ) (D : Cov) (M : Measure Sm)
    (v : WeightedKernels) (x : StepInput σ hσ) (Z : Finset Blk) (φ : Field σ hσ Z) :
    stepInputK L 1 D.Cp (concreteStep L hL d D M id v x) Z φ =
    concreteK L hL d D M id x Z φ := by
  unfold stepInputK concreteStep
  dsimp only
  rw [add_sub_cancel]

namespace Orbit
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ} (O : Orbit P e)

abbrev law (i : ℕ) := (O.J i).M.P
abbrev space := fsp O.S.par P.L P.odd
abbrev coord := Flow.FC.crd O.S.par P.L P.odd
abbrev scale (i : ℕ) := lv O.S.par P.L i

def rep (i : ℕ) (p : Fin 3) (z : E3) := ((O.x i).w.rep p (WithLp.toLp 2 z)).re

def realState (i : ℕ) : Ust Sm :=
  ⟨O.gk i, O.μk i, O.rep i 0, O.rep i 1, O.rep i 2,
    fun X φ => ((O.x i).R X (restrictSmooth O.S.rg.σ O.S.rg.hσ X φ)).re⟩

theorem real_rep (i : ℕ) (p : Fin 3) :
    (O.x i).w.rep p =ᵐ[volume] fun z => (O.rep i p (WithLp.ofLp z) : ℂ) := by
  filter_upwards [realKernelSpace_rep (O.u i).2.2.2 p] with z hz
  exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hz)).symm

theorem real_R (i : ℕ) (X : Finset Blk) (φ : Sm) :
    (O.x i).R X (restrictSmooth O.S.par.σ (by exact O.S.rg.hσ) X φ) = ((O.realState i).R X φ : ℂ) :=
  (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr
    ((O.S.rg.rem_class (O.u i).2.2.1).real X _))).symm

theorem real_K (i : ℕ) (X : Finset Blk) (φ : Sm) :
    O.kNorm i X φ = (O.space.Kf (O.realState i) (O.D i) X φ : ℂ) := by
  have h := localQV_ofReal O.S.par (j := 0) P.odd O.S.rg.hσ X
    ⟨(O.D i).C, O.rep i 0, O.rep i 1, O.rep i 2⟩ (O.x i).w
    (O.real_rep i 0) (O.real_rep i 1) (O.real_rep i 2) (O.gk i) (O.μk i) φ
  rw [lv_zero] at h
  unfold kNorm stepInputK
  rw [FSp.Kf, Complex.ofReal_add, O.xg, O.xm]
  exact congrArg₂ (· + ·) h (O.real_R i X φ)

theorem k_eq (i : ℕ) : O.kReal i = O.space.Kf (O.realState i) (O.D i) := by
  funext X φ
  rw [kReal, O.real_K, Complex.ofReal_re]

theorem lv_next (i : ℕ) (φ : Sm) : O.scale (i+1) φ = O.scale 1 (O.scale i φ) := by
  unfold scale
  rw [lv_succ _ _ P.odd.pos, show (1:ℕ) = 0+1 from rfl, lv_succ _ _ P.odd.pos 0, lv_zero]

theorem k_succ (i : ℕ) {Z : Finset Blk} (hZ : IsPoly P.L 1 Z) (φ : Sm) :
    O.kNorm (i+1) (Z.image (blockAtLayer 0)) (O.scale 1 φ) =
      (FSp.Kn O.coord (O.law i) id (O.realState i) (O.D i) Z φ : ℂ) := by
  have hx : O.x i = ⟨(O.realState i).g, (O.realState i).μ, (O.x i).w, (O.x i).R⟩ := by
    change O.x i = ⟨(O.gk i : ℂ),(O.μk i : ℂ),_,_⟩
    rw [← O.xg, ← O.xm]
  unfold kNorm
  rw [O.step, ← O.cp, layer_input P.odd.pos hZ]
  change stepInputK P.L 1 (O.D i).Cp (concreteStep P.L P.odd O.S.par.dφ (O.D i)
    (O.law i) id (O.J i).v (O.x i)) _ _ = _
  rw [step_add_back, hx]
  exact concreteK_ofReal O.S.par O.S.rg.hσ P.odd (O.law i) id (O.realState i) (O.D i)
    (O.x i).w (O.x i).R (O.real_R i) (O.real_rep i 0) (O.real_rep i 1) (O.real_rep i 2) hZ φ

theorem K_succ_lift (i : ℕ) {Z : Finset Blk} (hZ : IsPoly P.L 1 Z) (φ : Sm) :
    O.K (liftX i Z) φ = FSp.Kn O.coord (O.law i) id (O.realState i) (O.D i) Z (O.scale i φ) := by
  have h : IsPoly P.L (i+1) (liftX i Z) := by
    refine ⟨(conn_map (inj i) (touch P.odd.pos i) _).mpr hZ.1, ?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact congrArg (i+·) (hZ.2 y hy)
  have he : (liftX i Z).image (blockAtLayer 0) = Z.image (blockAtLayer 0) := by
    unfold liftX
    rw [image_image]
    rfl
  rw [O.K_poly h, he]
  change (O.kNorm _ _ (O.scale (i+1) φ)).re = _
  rw [O.lv_next, O.k_succ i hZ, Complex.ofReal_re]

end Orbit
end
end ConformalPhi4.BMS
