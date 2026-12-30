import ConformalQFT.WightmanDoubleHeight

/-! Commuting the two imaginary regulators for compactly supported
tests in the real projective chart. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Projective
open Wick
noncomputable section
set_option maxHeartbeats 1450000
attribute [local instance] cyclic_complete
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {A : Motion} {n : ℕ} {K : Set (Sites n)} {z : Points n} {s t : ℝ}

def pulled (V : Word → H) (Δ : ℝ) (A : Motion) (s : ℝ) (z : Points n) : cyclic V :=
  multiplier Δ (extend A) z • state V (twiceRaised A s z)

lemma pulled_zero (V : Word → H) (Δ : ℝ) (A : Motion) (z : Points n) :
    pulled V Δ A 0 z = transformed V Δ A z := by rw [pulled,twice_zero]; rfl

lemma compact_control (Δ : ℝ) (hK : IsCompact K) (h : regular A K) :
    ∃ R : ℝ, 32 ≤ R ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ x ∈ K, ∀ s ∈ Icc (0:ℝ) 1,
      ‖multiplier Δ (extend A) (plane (height t) x)‖ ≤ R ∧
      twiceRaised A s (plane (height t) x) ∈ window n (R/t) := by
  let T := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ K
  have hT : IsCompact T := isCompact_Icc.prod (isCompact_Icc.prod hK)
  let g (q : ℝ × ℝ × Sites n) := twiceRaised A q.1 (verticalPoint q.2)
  let b (q : ℝ × ℝ × Sites n) := multiplier Δ (extend A) (verticalPoint q.2)
  have h₁ : ContinuousOn g T := fun q hq =>
    (twice_cont continuousAt_fst (verticalPoint_cont.comp continuous_snd).continuousAt
      (h _ hq.2.1 _ hq.2.2).1).continuousWithinAt
  have h₂ : ContinuousOn b T := fun q hq =>
    ((multiplier_analytic Δ (h _ hq.2.1 _ hq.2.2).1).continuousAt.comp
      (f := fun y : ℝ × ℝ × Sites n => verticalPoint y.2) (x := q)
      (verticalPoint_cont.comp continuous_snd).continuousAt).continuousWithinAt
  obtain ⟨M,hM⟩ := hT.exists_bound_of_continuousOn h₁
  obtain ⟨N,hN⟩ := hT.exists_bound_of_continuousOn h₂
  let R := 33 + |M| + |N|
  have hr : 32 ≤ R := by unfold R; linarith [abs_nonneg M,abs_nonneg N]
  refine ⟨R,hr,fun t ht x hx s hs => ?_⟩
  have hq : (s,t,x) ∈ T := ⟨hs,Ioc_subset_Icc_self ht,hx⟩
  refine ⟨(hN _ hq).trans (by unfold R; linarith [le_abs_self N,abs_nonneg M]),?_,?_⟩
  · refine buffer_mono ?_ (h.double hx ht hs.1)
    have hp := ht.1
    have hR : 0 < R := by linarith
    rw [div_div_eq_mul_div,div_le_iff₀ hR]
    nlinarith
  intro i
  have h₃ := (norm_le_pi_norm (g (s,t,x) i) 0).trans ((norm_le_pi_norm _ i).trans (hM _ hq))
  exact h₃.trans_lt ((show M < R by unfold R; linarith [le_abs_self M,abs_nonneg N]).trans_le
    (le_div_self (by linarith) ht.1 ht.2))

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) (hd : Δ ≤ 1)
include hi hc hv he hd

lemma pulled_analytic (hp : valid (extend A) z) (hu : twiceRaised A s z ∈ buffer n 0) :
    AnalyticAt ℂ (pulled V Δ A s) z := by
  have h : AnalyticAt ℂ (twiceRaised A s) z :=
    (mapped_analytic hp).add analyticAt_const
  exact (multiplier_analytic Δ hp).smul ((state_analytic hi hc hv he hd _ _ hu).comp h)

lemma pulled_control (hK : IsCompact K) (h : regular A K) :
    ∃ C, ∀ s ∈ Icc (0:ℝ) 1, controlled (pulled V Δ A s) K (degree n) C := by
  obtain ⟨R,hR,hb⟩ := compact_control Δ hK h
  refine ⟨R*pointConst ν n*R^degree n,fun s hs t ht x hx =>
    ⟨pulled_analytic hi hc hv he hd (h t (Ioc_subset_Icc_self ht) x hx).1
      (h.double_mem hx ht hs.1),?_⟩⟩
  obtain ⟨hm,hw⟩ := hb t ht x hx s hs
  have hp := ht.1
  have hr : 1 ≤ R/t := (one_le_div hp).mpr (by linarith [ht.2])
  have h' := packet_bound hi hc he hv hd hr hw
  rw [pulled,norm_smul]
  have h₁ : ‖state V (twiceRaised A s (plane (height t) x))‖ ≤ _ :=
    ((cyclic V).norm_orthogonalProjectionOnto_apply_le _).trans h'
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hm h₁ (norm_nonneg _) (by linarith))
    (by positivity : 0 ≤ t^degree n)).trans_eq ?_
  rw [div_pow]
  field_simp

lemma pulled_cont {X : Type} [TopologicalSpace X] {q : X} {z : X → Points n} {s : X → ℝ}
    (hz : ContinuousAt z q) (hs : ContinuousAt s q) (hp : valid (extend A) (z q))
    (h : twiceRaised A (s q) (z q) ∈ buffer n 0) :
    ContinuousAt (fun y => pulled V Δ A (s y) (z y)) q := by
  have h₁ : ContinuousAt (fun y => multiplier Δ (extend A) (z y)) q :=
    (multiplier_analytic Δ hp).continuousAt.comp hz
  have h₂ : ContinuousAt (fun y => state V (twiceRaised A (s y) (z y))) q :=
    (state_analytic hi hc hv he hd n _ h).continuousAt.comp
      (f := fun y => twiceRaised A (s y) (z y)) (x := q) (twice_cont hs hz hp)
  exact h₁.smul h₂

lemma pulled_near (h : regular A K) (ht : t ∈ Ioc (0:ℝ) 1) {x : Sites n} (hx : x ∈ K) :
    ∀ᶠ q in 𝓝 ((0:ℝ),x), ContinuousAt
      (fun y : ℝ × Sites n => pulled V Δ A y.1 (plane (height t) y.2)) q := by
  let z (p : ℝ × Sites n) := plane (height t) p.2
  have hz : Continuous z := (plane_continuous _).comp continuous_snd
  have h₁ : valid (extend A) (z (0,x)) := (h _ (Ioc_subset_Icc_self ht) _ hx).1
  have h₂ : twiceRaised A 0 (z (0,x)) ∈ buffer n 0 := h.double_mem hx ht le_rfl
  have h₃ := twice_cont (s := Prod.fst) (z := z) (x := (0,x)) continuousAt_fst hz.continuousAt h₁
  filter_upwards [(hz.tendsto (0,x)).eventually ((valid_open _ _).mem_nhds h₁),
    h₃.eventually ((buffer_open n 0).mem_nhds h₂)] with q hq hq'
  have hp : valid (extend A) (z q) := hq
  exact pulled_cont hi hc hv he hd (z := z) (s := Prod.fst) (q := q)
    hz.continuousAt continuousAt_fst hp hq'

lemma pull_limit (hK : IsCompact K) (h : regular A K) (f : PatchTest K) :
    Tendsto (fun s => ∫ x, f.val x • pulled V Δ A s (realSites x)) (𝓝[>] 0)
      (𝓝 (patchLimit (pulled V Δ A 0) f)) := by
  obtain ⟨C,hC⟩ := pulled_control hi hc hv he hd hK h
  refine deform_limit (G := pulled V Δ A) hK hC ?_
    (fun _ ht _ hx => pulled_near hi hc hv he hd h ht hx) f
  intro s hs x hx
  refine pulled_analytic hi hc hv he hd (h.real hx) ?_
  rw [twice_real]
  exact plane_mem _ (by simpa using hs.1)

end
end ConformalQFT.Spacetime.Projective
