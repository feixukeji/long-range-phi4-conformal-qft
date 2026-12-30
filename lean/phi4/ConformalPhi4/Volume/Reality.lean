import ConformalPhi4.Volume.BulkTail

/-! Reality of the actual torus activity. The extraction coefficients
are real already before exploiting translation invariance. -/
open MeasureTheory Finset
open scoped ComplexConjugate
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Reblock Extraction Classical

variable {a L : ℕ} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε}

lemma real_iter {f : ℝ → ℂ} (hf : ∀ t, conj (f t) = f t) (n : ℕ) (s : ℝ) :
    conj (iteratedDeriv n f s) = iteratedDeriv n f s := by
  have he : Complex.conjCLE ∘ f = f := funext hf
  have h := Complex.conjCLE.iteratedFDeriv_comp_left (f := f) (x := s) (i := n)
  rw [he] at h
  rw [iteratedDeriv_eq_iteratedFDeriv]
  exact (congrArg (fun D : ℝ [×n]→L[ℝ] ℂ => D (fun _ => 1)) h).symm

lemma real_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ}
    (hf : ∀ x, conj (f x) = f x) : conj (∫ x, f x ∂μ) = ∫ x, f x ∂μ := by
  rw [← integral_conj]; exact integral_congr_ae (ae_of_all _ hf)

lemma real_remainder (n : ℕ) (g m : ℂ) (ct : ℝ) (u v w : ℂ) (f : Fin 3 → ℂ)
    (hg : conj g = g) (hm : conj m = m) (hu : conj u = u) (hv : conj v = v)
    (hw : conj w = w) (hf : ∀ i, conj (f i) = f i) (i : Fin 6) :
    conj (remainderCoefficients n g m ct u v w f i) = remainderCoefficients n g m ct u v w f i := by
  fin_cases i <;> simp [remainderCoefficients,← Complex.exp_conj,hg,hm,hu,hv,hw,hf,map_ofNat]

theorem real_coef (h : A.Critical g m) (n : ℕ) (X : Finset Blk) (i : Fin 6) :
    conj (stepRCoef P.L ε A.J.D.cov A.J.M.P (A.input g m n) X i) =
      stepRCoef P.L ε A.J.D.cov A.J.M.P (A.input g m n) X i := by
  let u := A.input g m n
  let R := restrictSmooth A.S.rg.σ A.S.rg.hσ X
  have hu := A.S.rg.real_input (A.path g m n)
  have hr (φ) : conj (u.R X φ) = u.R X φ := by
    by_cases hp : IsPoly P.L 0 X
    · exact Complex.conj_eq_iff_im.mpr (hu.2.2.2 X hp φ)
    rw [show u.R X φ = 0 from (h.adm n).support X hp φ,map_zero]
  have hj (v : BMS.Field A.S.rg.σ A.S.rg.hσ X) (k : ℕ) :
      conj (iteratedDeriv k (fun t : ℝ => averagedR A.J.M.P R (u.R X) (t • v)) 0) =
      iteratedDeriv k (fun t : ℝ => averagedR A.J.M.P R (u.R X) (t • v)) 0 :=
    real_iter (fun t => real_integral fun ζ => hr _) _ _
  have hg : conj u.g = u.g := Complex.conj_eq_iff_im.mpr hu.1
  have hm : conj u.m = u.m := Complex.conj_eq_iff_im.mpr hu.2.1
  change conj (stepRCoef P.L ε A.J.D.cov A.J.M.P u X i) = _
  unfold stepRCoef extractR
  apply real_remainder _ _ _ _ _ _ _ _ hg hm (hj _ _) (hj _ _) (hj _ _)
  intro j
  dsimp only
  rw [map_div₀,map_sub,map_sub,hj,hj,hj,map_ofNat]

theorem real_zero (h : A.Critical g m) (n : ℕ) (W : Finset Blk) (l : Blk) :
    conj (localZero A g m n W l) = localZero A g m n W l := by
  have hg : conj (A.input g m n).g = (A.input g m n).g := by rw [← quartic_eq]; simp
  simp [localZero,stepF₀,extractF₀,wickConstant,hg,real_coef h n,map_ofNat]

theorem real_field (h : A.Critical g m) (n : ℕ) (φ : Sm) (W : Finset Blk) (l : Blk) :
    conj (localField A g m n φ W l) = localField A g m n φ W l := by
  have hg : conj (A.input g m n).g = (A.input g m n).g := by rw [← quartic_eq]; simp
  have hh := real_zero h n W l
  unfold localZero stepF₀ at hh
  unfold localField stepF₁ extractF₁
  rw [map_sub,map_add,hh]
  refine congrArg (· - _) (congrArg₂ (· + ·) ?_ ?_)
  · unfold extractQ
    rw [map_mul]
    simp only [map_pow,map_mul,hg,Complex.conj_ofReal]
    exact congrArg (_ * ·) (real_integral fun x => by simp [map_ofNat])
  unfold localExtractR
  rw [map_sum]
  refine sum_congr rfl fun X hx => ?_
  rw [map_sum]
  refine sum_congr rfl fun x _ => real_integral fun y => ?_
  simp [extractionPolynomial,real_coef h n]

variable [NeZero a] [NeZero P.L]
theorem torusK_real (h : A.Critical g m) (n : ℕ) (X : Finset (Site a)) (φ : Sm) :
    conj (torusK A g m n a X φ) = torusK A g m n a X φ := by
  induction n generalizing a X φ with
  | zero => simp [torusK]
  | succ n ih =>
    let s := actual a A g m n φ
    let k := inNoise (L := P.L) ε φ (torusK A g m n (a*P.L))
    have hv (x) : conj (s.v x) = s.v x := Complex.conj_ofReal _
    have hp (x ζ) : conj (s.p x ζ) = s.p x ζ := by
      simp only [s,actual,Slice.initial,map_sub,bare,Complex.conj_ofReal]
    have hk (Y ζ) : conj (k Y ζ) = k Y ζ := ih Y _
    have hf (W i) : conj (s.factor W i) = s.factor W i := by
      simp only [Slice.factor,← Complex.exp_conj,map_add]
      simp only [s,actual,Slice.initial,pinnedExtract,real_zero h n,real_field h n]
    have he (i) : conj (s.vac i) = s.vac i := by
      simp only [Slice.vac,map_prod,← Complex.exp_conj]
      simp only [s,actual,Slice.initial,pinnedExtract,real_zero h n]
    have hu (i) : conj (s.grouped i) = s.grouped i := by
      simp only [Slice.grouped,Extraction.wt,map_prod,hv]
    have hs (Y) : conj (s.integrated (lawAt A a) k Y) = s.integrated (lawAt A a) k Y := by
      unfold Slice.integrated 𝒮 Extraction.act
      rw [map_sum]
      refine sum_congr rfl fun C _ => ?_
      rw [wgt]
      split
      · rw [map_mul]
        refine congrArg₂ (· * ·) (real_integral fun ζ => ?_) ?_
        · simp only [Pi.mul_apply,Finset.prod_apply,map_mul,map_prod,hk,hp]
        simp only [Extraction.wt,map_prod,hv]
      exact map_zero _
    rw [torusK]
    change conj (s.output (lawAt A a) k X) = s.output (lawAt A a) k X
    simp only [Slice.output,extr,Extraction.act,term,newW,Kt,Jp,Extraction.wt,
      apply_ite (conj : ℂ → ℂ),map_mul,map_sum,map_prod,map_sub,map_inv₀,map_one,map_zero,
      he,hu,hf,hs]

end
end ConformalPhi4.Volume
