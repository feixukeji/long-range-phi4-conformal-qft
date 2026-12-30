import ConformalQFT.WightmanStrip
import ConformalQFT.Hilbert

/-! Imaginary angles act isometrically. Their adjoints are obtained by
reversing the angle. Each insertion may have its own width of analytic
continuation; there is no common-domain assumption on the dense family. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r s : ℝ}

def strip (f : ℂ → E) : Prop := ∃ r > (0:ℝ), AnalyticOnNhd ℂ f (band r)

lemma band_sub (h : r ≤ s) : band r ⊆ band s :=
  fun _ hx => ⟨(neg_le_neg h).trans_lt hx.1,hx.2.trans_le h⟩

def it (b : ℝ) := (b:ℂ)*Complex.I

lemma it_mem (hr : 0 < r) (b : ℝ) : it b ∈ band r := by
  simp [it,band,hr]

@[simp] lemma conj_it (b : ℝ) : conj (it b) = it (-b) := by simp [it]
@[simp] lemma it_neg (b : ℝ) : it (-b) = -it b := by simp [it]

lemma strip.eq {f g : ℂ → E} (hf : strip f) (hg : strip g)
    (he : ∀ᶠ t : ℝ in 𝓝 0, f t = g t) (b : ℝ) : f (it b) = g (it b) := by
  obtain ⟨r,hr,hf⟩ := hf
  obtain ⟨s,hs,hg⟩ := hg
  have h := lt_min hr hs
  refine identity_real (band_connected _) (band_zero h)
    (hf.mono (band_sub (min_le_left ..))) (hg.mono (band_sub (min_le_right ..)))
    ?_ (it_mem h b)
  simpa only [zero_add] using he.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))

lemma strip.neg {f : ℂ → E} (hf : strip f) : strip (fun z => f (-z)) := by
  obtain ⟨r,hr,hf⟩ := hf
  refine ⟨r,hr, fun z hz => (hf _ (show -z ∈ band r from ?_)).comp
    (f := fun z => -z) analyticAt_id.neg⟩
  simp only [band,mem_ofPred,Complex.neg_re]
  exact ⟨neg_lt_neg hz.2,neg_lt.mp (by simpa using hz.1)⟩

lemma strip.inner {f g : ℂ → H} (hf : strip f) (hg : strip g) :
    strip (fun z => ⟪f (conj z),g z⟫_ℂ) := by
  obtain ⟨r,hr,hf⟩ := hf
  obtain ⟨s,hs,hg⟩ := hg
  refine ⟨_,lt_min hr hs,DifferentiableOn.analyticOnNhd ?_ (band_open _)⟩
  intro z hz
  have h1 : conj z ∈ band r := band_sub (min_le_left r s) hz
  have h2 := hg _ (band_sub (min_le_right r s) hz)
  have hd := (hf _ h1).differentiableAt.comp_semilinear₁ (starRingEnd ℂ) (innerSL ℂ)
  rw [starRingEnd_self_apply] at hd
  exact (hd.clm_apply h2.differentiableAt).differentiableWithinAt

lemma strip.const (v : E) : strip (fun _ => v) :=
  ⟨1,one_pos,analyticOnNhd_const⟩

variable {ι : Type} {V : ι → H} {F : ι → ℂ → H}

lemma imag_gram (ha : ∀ i, strip (F i)) (hs : ∀ i j,
    ∀ᶠ x : ℝ in 𝓝 0, ⟪F i x,F j (-x)⟫_ℂ = ⟪V i,V j⟫_ℂ) (b : ℝ) (i j : ι) :
    ⟪F i (it b),F j (it b)⟫_ℂ = ⟪V i,V j⟫_ℂ := by
  have he := (strip.inner (ha i) (ha j).neg).eq (strip.const ⟪V i,V j⟫_ℂ)
    (by simpa only [Complex.conj_ofReal,Complex.ofReal_neg] using hs i j) (-b)
  simpa only [conj_it,neg_neg,it_neg,map_neg] using he

private lemma imag_adj (ha : ∀ i, strip (F i)) (hs : ∀ i j,
    ∀ᶠ x : ℝ in 𝓝 0, ⟪F i x,V j⟫_ℂ = ⟪V i,F j x⟫_ℂ) (b : ℝ) (i j : ι) :
    ⟪F i (it (-b)),V j⟫_ℂ = ⟪V i,F j (it b)⟫_ℂ := by
  have he := (strip.inner (ha i) (strip.const (V j))).eq
    (strip.inner (strip.const (V i)) (ha j))
    (by simpa only [Complex.conj_ofReal] using hs i j) b
  simpa only [conj_it] using he

theorem angular_unitary [CompleteSpace H] (hd : Dense (Submodule.span ℂ (range V) : Set H))
    (ha : ∀ i, strip (F i)) (hs : ∀ i j,
      ∀ᶠ x : ℝ in 𝓝 0, ⟪F i x,F j (-x)⟫_ℂ = ⟪V i,V j⟫_ℂ)
    (hs' : ∀ i j, ∀ᶠ x : ℝ in 𝓝 0, ⟪F i x,V j⟫_ℂ = ⟪V i,F j x⟫_ℂ)
    (b : ℝ) : ∃ U : H ≃ₗᵢ[ℂ] H, ∀ i, U (V i) = F i (it b) := by
  let W (i : ι) := F i (it b)
  have hg := imag_gram ha hs b
  obtain ⟨T,_,ht⟩ := extend_contraction V W hd (by
    intro n x a
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [← inner_self_eq_norm_sq (𝕜 := ℂ),sum_inner,inner_sum,inner_smul_left,
      inner_smul_right,W,hg,le_refl])
  have hi (u v : H) : ⟪T u,T v⟫_ℂ = ⟪u,v⟫_ℂ := by
    have hh (i : ι) : (innerSL ℂ (T (V i))).comp T = innerSL ℂ (V i) := by
      refine ContinuousLinearMap.ext_on hd ?_
      rintro _ ⟨j,rfl⟩
      change ⟪T (V i),T (V j)⟫_ℂ = _
      rw [ht,ht]
      exact hg i j
    have he : (innerSL ℂ (T v)).comp T = innerSL ℂ v := by
      refine ContinuousLinearMap.ext_on hd ?_
      rintro _ ⟨i,rfl⟩
      change ⟪T v,T (V i)⟫_ℂ = ⟪v,V i⟫_ℂ
      rw [← inner_conj_symm,← inner_conj_symm v]
      exact congrArg (starRingEnd ℂ) (DFunLike.congr_fun (hh i) v)
    rw [← inner_conj_symm,← inner_conj_symm u]
    exact congrArg (starRingEnd ℂ) (DFunLike.congr_fun he u)
  have hr (i : ι) : T (F i (it (-b))) = V i := by
    apply sub_eq_zero.mp
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    have he : ⟪V i,T (F i (it (-b)))⟫_ℂ = ⟪V i,V i⟫_ℂ := by
      have h' : (innerSL ℂ (F i (it (-b)))) = (innerSL ℂ (V i)).comp T := by
        refine ContinuousLinearMap.ext_on hd ?_
        rintro _ ⟨j,rfl⟩
        change ⟪F i (it (-b)),V j⟫_ℂ = ⟪V i,T (V j)⟫_ℂ
        rw [ht]
        exact imag_adj ha hs' b i j
      exact (DFunLike.congr_fun h'.symm _).trans (imag_gram ha hs (-b) i i)
    have he' := congrArg (starRingEnd ℂ) he
    rw [inner_conj_symm,inner_conj_symm] at he'
    rw [inner_sub_left,inner_sub_right,inner_sub_right,hi,imag_gram ha hs,he,he']
    ring
  have hw : Dense (Submodule.span ℂ (range W) : Set H) := by
    have h' : DenseRange T := by
      change Dense (LinearMap.range T.toLinearMap : Set H)
      exact hd.mono (Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ⟨_,hr i⟩))
    have he : W = T ∘ V := funext fun i => (ht i).symm
    rw [he,Set.range_comp]
    change Dense (Submodule.span ℂ (T.toLinearMap '' range V) : Set H)
    rw [← Submodule.map_span]
    exact h'.dense_image T.continuous hd
  exact extend_unitary V W hd hw fun i j => (hg i j).symm

end
end ConformalQFT.Spacetime.Wick
