import ConformalPhi4.Volume.Translate

/-! The A11 data descend to a small set with a distinguished site. -/
open Finset MeasureTheory
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {a L σ : ℕ} {W : Finset Blk} {l : Blk} {φ : Sm}

lemma offset_periodic (hp : φ ∈ periodicSet a) {t : Grid} (ht : reduce a t = 0) :
    shiftSmooth (offset t) φ = φ := by
  have hm (i) : (0:ℤ) ≡ t i [ZMOD a] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (by rw [Int.cast_zero]; exact (congrFun ht i).symm)
  choose z hz using fun i => Int.modEq_iff_add_fac.mp (hm i)
  ext x
  have e : (euclid (x - offset t)) + shift a z = euclid x := by
    ext i
    change x i - (t i:ℝ) + (a:ℝ)*(z i:ℝ) = _
    rw [hz]; push_cast
    change _ = x i
    ring
  have he := hp (euclid (x - offset t)) z
  rw [e] at he
  exact he.symm

lemma translate_Q (t : Grid) (L : ℕ) (d : ℝ) (C : Cov) (g : ℂ)
    (W : Finset Blk) (l : Blk) (hσ : 2 ≤ σ) (φ : Sm) :
    extractQ L d C g (W.image (translateBlock t))
      (restrictSmooth σ hσ {translateBlock t l} (shiftSmooth (offset t) φ)) =
    extractQ L d C g W (restrictSmooth σ hσ {l} φ) := by
  unfold extractQ
  refine congrArg (g ^ 2 * ·) (translate_block_int t l ?_)
  intro y hy
  dsimp only
  rw [value_smooth _ _ ((translate_cb t l y).mpr hy),value_smooth _ _ hy,
    shiftSmooth_apply,add_sub_cancel_right,translate_section,translate_section,translate_section]

variable {K₁ ε : ℝ} {hσ : 2 ≤ σ} {C : CovarianceData K₁ σ L ε}
  {M : FluctuationLaw C} {u : StepInput σ hσ} {B R κ c b δ η : ℝ}

lemma translate_R_sum (ho : Odd L) (hu : InStepRange L B R κ c ε b δ η u)
    (t : Grid) (W : Finset Blk) (l : Blk)
    (F G : (Fin 6 → ℂ) → Blk → ℂ)
    (he : ∀ r x, up (L := L) x = l → F r (translateBlock (stretch L t) x) = G r x) :
    let q := stepRCoef L ε C.cov M.P u
    (∑ X ∈ FSp.clos L (W.image (translateBlock t)),
      ∑ x ∈ X.filter (fun x => up (L := L) x = translateBlock t l), F (q X) x) =
      ∑ X ∈ FSp.clos L W, ∑ x ∈ X.filter (fun x => up (L := L) x = l), G (q X) x := by
  intro q
  have hi : Function.Injective (translateBlock (stretch L t)) :=
    (blockTranslation (stretch L t)).injective
  rw [translate_clos ho,sum_image (image_injective hi).injOn]
  refine sum_congr rfl fun X hX => ?_
  obtain ⟨_,hp,hn,_⟩ := mem_filter.mp hX
  have eq : q (X.image (translateBlock (stretch L t))) = q X :=
    funext (stepRCoef_shift M u hu.symmetry _ hp
      (hu.regular _ (translate_small ho.pos _ hp hn)))
  rw [translate_fibre ho.pos,sum_image hi.injOn,eq]
  exact sum_congr rfl fun x hx => he _ x (mem_filter.mp hx).2

theorem translate_F₀ (ho : Odd L) (hu : InStepRange L B R κ c ε b δ η u)
    (t : Grid) (W : Finset Blk) (l : Blk) :
    stepF₀ L ε C.cov M.P u (W.image (translateBlock t)) (translateBlock t l) =
      stepF₀ L ε C.cov M.P u W l := by
  unfold stepF₀ extractF₀
  rw [translate_block_int t l (fun y _ => translate_section t L (scalingDimension ε) C.cov 4 W y)]
  exact congrArg (_ + ·) (translate_R_sum (M := M) ho hu t W l
    (fun r _ => wickConstant ((L:ℝ)^(-(2*scalingDimension ε))*C.cov.Cp 0) r)
    (fun r _ => wickConstant ((L:ℝ)^(-(2*scalingDimension ε))*C.cov.Cp 0) r)
    (fun _ _ _ => rfl))

def rTerm (L : ℕ) (d : ℝ) {l : Blk} (ψ : BMS.Field σ hσ {l})
    (r : Fin 6 → ℂ) (x : Blk) :=
  ∫ y in cb x, extractionPolynomial r
    ((L:ℝ)^(-d) * blockValue ψ ((L:ℝ)⁻¹ • y))
    (fun ν => (L:ℝ)^(-d-1) * blockPartial ψ ν ((L:ℝ)⁻¹ • y))

lemma translate_rTerm (ho : Odd L) (d : ℝ) (hσ : 2 ≤ σ) (φ : Sm) (t : Grid)
    (r : Fin 6 → ℂ) (x : Blk) (hx : up (L := L) x = l) :
    rTerm L d (restrictSmooth σ hσ {translateBlock t l} (shiftSmooth (offset t) φ)) r
      (translateBlock (stretch L t) x) = rTerm L d (restrictSmooth σ hσ {l} φ) r x := by
  unfold rTerm
  refine translate_block_int (stretch L t) x ?_
  intro y hy
  have hy' : (L:ℝ)⁻¹ • y ∈ cb l := hx ▸ shrink_cb ho x ⟨y,hy,rfl⟩
  have hz := (translate_cb t l _).mpr hy'
  have he : (L:ℝ)⁻¹ • (y + offset (stretch L t)) = (L:ℝ)⁻¹ • y + offset t := by
    have h : (L:ℝ) ≠ 0 := by exact_mod_cast ho.pos.ne'
    ext i
    simp only [offset,stretch,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Int.cast_mul,Int.cast_natCast]
    field_simp
  rw [he,value_smooth _ _ hz,value_smooth _ _ hy',shiftSmooth_apply,add_sub_cancel_right]
  refine congrArg (extractionPolynomial _ _) (funext fun ν => ?_)
  rw [partial_smooth _ _ ν hz,partial_smooth _ _ ν hy',pd_shiftSmooth,
    shiftSmooth_apply,add_sub_cancel_right]

theorem translate_F₁ (ho : Odd L) (hu : InStepRange L B R κ c ε b δ η u)
    (t : Grid) (W : Finset Blk) (l : Blk) (φ : Sm) :
    stepF₁ L ε C.cov M.P u (W.image (translateBlock t)) (translateBlock t l)
        (restrictSmooth σ hσ {translateBlock t l} (shiftSmooth (offset t) φ)) =
      stepF₁ L ε C.cov M.P u W l (restrictSmooth σ hσ {l} φ) := by
  have hf := translate_F₀ (M := M) ho hu t W l
  unfold stepF₀ at hf
  unfold stepF₁ extractF₁
  rw [hf,translate_Q]
  exact congrArg (fun z => _ + z - _) (translate_R_sum (M := M) ho hu t W l
    (rTerm L (scalingDimension ε)
      (restrictSmooth σ hσ {translateBlock t l} (shiftSmooth (offset t) φ)))
    (rTerm L (scalingDimension ε) (restrictSmooth σ hσ {l} φ))
    (translate_rTerm ho _ _ φ t))

end
end ConformalPhi4.Volume
