import ConformalPhi4.Limit.Input

/-! 实轨道上的标记可在实数上作常数投影。对核只使用几乎处处实值性。
对提取喷射用复共轭作为实线性等距映射。 -/
open MeasureTheory MeasureTheory.Measure Filter Finset
open scoped ComplexConjugate
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Tiling Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ : ℝ} {A : D.Dynamics P ε} {X : Finset Blk} {σ : ℕ} {hσ : 2 ≤ σ}

def RealMark (A : D.Dynamics P ε) (w : Data A) := ∀ X φ, conj (w X φ) = w X φ

lemma potential_conj {g m : ℂ} (h : conj g = g) (h' : conj m = m)
    (c : ℝ) (φ : BMS.Field σ hσ X) :
    conj (potential Set.univ g m c φ) = potential Set.univ g m c φ := by
  simp [potential,← integral_conj,h,h']

lemma localQ_conj {g : ℂ} (h : conj g = g) {w : WeightedKernels}
    (hw : ∀ p, ∀ᵐ x : R3, (w.rep p x).im = 0)
    (L i : ℕ) (C : E3 → ℝ) (φ : BMS.Field σ hσ X) :
    conj (localQ L i g C w φ) = localQ L i g C w φ := by
  unfold localQ
  split
  swap
  · exact map_zero _
  rw [map_mul,map_pow,h,← integral_conj]
  apply congrArg (g^2 * ·)
  have hd : QuasiMeasurePreserving (fun z : E3 × E3 => z.1 - z.2)
      (volume : Measure (E3 × E3)) volume := by
    rw [Measure.volume_eq_prod]
    exact quasiMeasurePreserving_fst.comp
      (measurePreserving_sub_prod (volume : Measure E3) volume).quasiMeasurePreserving
  have he := (PiLp.volume_preserving_toLp (ι := Fin 3)).quasiMeasurePreserving.comp hd
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (he.ae (hw 0)),ae_restrict_of_ae (he.ae (hw 1)),
    ae_restrict_of_ae (he.ae (hw 2))] with z h₀ h₁ h₂
  simp only [Function.comp_apply] at h₀ h₁ h₂
  simp only [map_mul,map_sub,Complex.conj_ofReal,map_ofNat,Complex.conj_eq_iff_im.mpr h₀,Complex.conj_eq_iff_im.mpr h₁,Complex.conj_eq_iff_im.mpr h₂]

lemma real_bulk (hc : A.Critical g μ) (n : ℕ) : RealMark A (A.bulkInput g μ n) := by
  have hr : RealInput P.L 0 (A.input g μ n) := A.S.rg.real_input _
  have hg := Complex.conj_eq_iff_im.mpr hr.1
  have hm := Complex.conj_eq_iff_im.mpr hr.2.1
  intro X φ
  by_cases hx : IsPoly P.L 0 X
  · unfold Dynamics.bulkInput stepInputK
    rw [map_add,map_mul,localQ_conj hg hr.2.2.1,← Complex.exp_conj,map_neg,potential_conj hg hm,
      Complex.conj_eq_iff_im.mpr (hr.2.2.2 X hx φ)]
  · rw [show A.bulkInput g μ n X φ = 0 from stepInputK_supported _ (hc.adm n).support X hx φ,
      map_zero]

lemma deriv_conj {f : ℝ → ℂ} (h : ∀ x, conj (f x) = f x) (j : ℕ) :
    conj (iteratedDeriv j f 0) = iteratedDeriv j f 0 := by
  have he : Complex.conjCLE ∘ f = f := funext h
  have e := Complex.conjCLE.iteratedFDeriv_comp_left (f := f) (x := 0) (i := j)
  rw [he] at e
  rw [iteratedDeriv_eq_iteratedFDeriv]
  exact (congrArg (fun T : ℝ [×j]→L[ℝ] ℂ => T (fun _ => 1)) e).symm

lemma real_coeff (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (X : Finset Blk) (j : Fin 6) :
    conj (stepRCoef P.L ε A.J.D.cov A.J.M.P (A.input g μ n) X j) =
      stepRCoef P.L ε A.J.D.cov A.J.M.P (A.input g μ n) X j := by
  let u := A.input g μ n
  have hr : RealInput P.L 0 u := A.S.rg.real_input _
  have hg := Complex.conj_eq_iff_im.mpr hr.1
  have hm := Complex.conj_eq_iff_im.mpr hr.2.1
  have hR (φ) : conj (u.R X φ) = u.R X φ :=
    Complex.conj_eq_iff_im.mpr ((A.S.rg.rem_class (A.path g μ n).2.2.1).real X φ)
  have hd (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) (k : ℕ) :
      conj (iteratedDeriv k (fun t : ℝ => averagedR A.J.M.P
        (fun ζ => restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ) (u.R X) (t • φ)) 0) =
        iteratedDeriv k (fun t : ℝ => averagedR A.J.M.P
        (fun ζ => restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ) (u.R X) (t • φ)) 0 :=
    deriv_conj (fun _ => by simp only [averagedR,← integral_conj,hR]) _
  change conj (stepRCoef P.L ε A.J.D.cov A.J.M.P u X j) = stepRCoef _ _ _ _ u X j
  have hz : conj (averagedR A.J.M.P (fun ζ => restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ) (u.R X) 0) = averagedR A.J.M.P (fun ζ => restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ) (u.R X) 0 := by simp only [averagedR,← integral_conj,hR]
  fin_cases j <;> simp [-smul_add,map_ofNat,hz,stepRCoef,extractR,remainderCoefficients,← Complex.exp_conj,hg,hm,hd]

lemma real_vac (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (W : Finset Blk) (l : Blk) :
    conj (stepF₀ P.L ε A.J.D.cov A.J.M.P (A.input g μ n) W l) =
      stepF₀ P.L ε A.J.D.cov A.J.M.P (A.input g μ n) W l := by
  have hr : RealInput P.L 0 (A.input g μ n) := A.S.rg.real_input _
  simp [map_ofNat,stepF₀,extractF₀,wickConstant,real_coeff,Complex.conj_eq_iff_im.mpr hr.1]

lemma real_extract (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (W : Finset Blk)
    (l : Blk) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ {l}) :
    conj (stepF₁ P.L ε A.J.D.cov A.J.M.P (A.input g μ n) W l φ) =
      stepF₁ P.L ε A.J.D.cov A.J.M.P (A.input g μ n) W l φ := by
  have hr : RealInput P.L 0 (A.input g μ n) := A.S.rg.real_input _
  simp [map_ofNat,stepF₁,extractF₁,extractQ,localExtractR,extractF₀,wickConstant,
    extractionPolynomial,← integral_conj,real_coeff,Complex.conj_eq_iff_im.mpr hr.1]

lemma finite_real {L : ℕ} {U : Finset Blk} {γ : Measure Sm}
    {v : Blk → ℂ} {k : Finset Blk → Sm → ℂ} {p : Blk → Sm → ℂ}
    {F : Finset Blk → Blk → ℂ} {E : Blk → ℂ}
    (hv : ∀ l, conj (v l) = v l) (hk : ∀ X ζ, conj (k X ζ) = k X ζ)
    (hp : ∀ l ζ, conj (p l ζ) = p l ζ) (hF : ∀ W l, conj (F W l) = F W l)
    (hE : ∀ l, conj (E l) = E l) :
    conj (finiteStep L γ U v k p F E X) = finiteStep L γ U v k p F E X := by
  have eq {ι : Type} (f : ι → ℂ) (h : ∀ x, conj (f x) = f x) :
      f = fun i => ((f i).re : ℂ) := funext fun i => (Complex.conj_eq_iff_re.mp (h i)).symm
  have eq' {ι α : Type} (f : ι → α → ℂ) (h : ∀ i x, conj (f i x) = f i x) :
      f = fun i x => ((f i x).re : ℂ) := funext fun i => eq _ (h i)
  rw [eq _ hv,eq' _ hk,eq' _ hp,eq' _ hF,eq _ hE]
  ·
    rw [finiteStep_ofReal L γ U (fun i => (v i).re) (fun Y ζ => (k Y ζ).re)
      (fun l ζ => (p l ζ).re) (fun W l => (F W l).re) (fun l => (E l).re)]
    exact Complex.conj_ofReal _

theorem real_oneMark (hc : A.Critical g μ) (n : ℕ) (j : E3 → ℝ) {w : Data A}
    (hw : RealMark A w) : RealMark A (oneMark A g μ n j w) := by
  have hr : RealInput P.L 0 (A.input g μ n) := A.S.rg.real_input _
  have hg := Complex.conj_eq_iff_im.mpr hr.1
  have hm := Complex.conj_eq_iff_im.mpr hr.2.1
  have h (a : ℂ) (ha : conj a = a) : RealMark A (corner A g μ n j w 0 a 0) := by
    intro X φ
    unfold corner
    split
    swap
    · exact map_zero _
    apply finite_real
    · intro l; split <;> simp [← Complex.exp_conj,potential_conj hg hm]
    · intro Y ζ; split <;> simp [ha,real_bulk hc n Y,hw Y,Volume.weight]
    · intro l ζ; split <;> simp [localP,← Complex.exp_conj,potential_conj hg hm]
    · intro W l; split <;> simp [real_vac,real_extract]
    · intro l; simp [real_vac]
  intro X φ
  rw [oneMark,Pi.sub_apply,Pi.sub_apply,map_sub,h 1 (map_one _) X,h 0 (map_zero _) X]

theorem real_unit (hc : A.Critical g μ) (n : ℕ) (B : Finset Blk) :
    RealMark A (unitMark A g μ n B) := by
  have hr : RealInput P.L 0 (A.input g μ n) := A.S.rg.real_input _
  have hg := Complex.conj_eq_iff_im.mpr hr.1
  have hm := Complex.conj_eq_iff_im.mpr hr.2.1
  intro X φ
  have hp (x) : conj (readAt A (potentialAt A g μ n) φ {x}) =
      readAt A (potentialAt A g μ n) φ {x} := by
    unfold readAt
    split
    · exact potential_conj hg hm _ _
    · simp
  have hk (Y) : conj (readAt A (A.bulkInput g μ n) φ Y) = readAt A (A.bulkInput g μ n) φ Y := by
    unfold readAt
    split
    · exact real_bulk hc n Y _
    · simp
  simp [unitMark,Ins.unitA,← Complex.exp_conj,hp,hk]

theorem real_propagate (hc : A.Critical g μ) (n : ℕ) (j : E3 → ℝ)
    {w : Data A} (hw : RealMark A w) (i : ℕ) : RealMark A (propagate A g μ n j w i) := by
  induction i with
  | zero => exact hw
  | succ i ih =>
    intro X φ
    rw [propagate,relabelRemainder]
    split
    · exact real_oneMark hc _ _ ih _ _
    · simp

end
end ConformalPhi4.Limit
