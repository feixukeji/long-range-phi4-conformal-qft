import ConformalQFT.RadialContraction
import ConformalQFT.PointRP
import ConformalQFT.Cayley
import ConformalQFT.Continuum

/-! Radial quantization from point insertions. We build the contraction
semigroup and the three symmetry actions on a common Hilbert space. -/
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexOrder ComplexConjugate
namespace ConformalQFT.Radial
open ConformalPhi4 Flow.FC
noncomputable section
set_option maxHeartbeats 1700000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {V : Tuple → H} {S : Moments} {Δ : ℝ} {ν : Law} {D : ℝ → H →L[ℂ] H}

variable (hi : IsScaleInvariantField Δ ν) (hs : HasPointwiseCorrelations ν S)
  (hd : Dense (Submodule.span ℂ (range V) : Set H))
  (hv : ∀ x y, ⟪V x,V y⟫_ℂ = (kernel Δ S x y : ℂ))
  (hD : ∀ t ≥ 0, ‖D t‖ ≤ 1 ∧ ∀ x, D t (V x) = shifted Δ V t x)

include hd in
lemma ext_generators {v w : H} (h : ∀ i, ⟪v,V i⟫_ℂ = ⟪w,V i⟫_ℂ) : v = w := by
  apply ext_inner_right ℂ
  have e : innerSL ℂ v = innerSL ℂ w := by
    refine ContinuousLinearMap.ext_on hd ?_
    rintro _ ⟨i,rfl⟩
    exact h i
  exact fun x => DFunLike.congr_fun e x

include hi hs hd hv hD in
theorem selfadjoint [CompleteSpace H] (t : ℝ) (ht : 0 ≤ t) :
    IsSelfAdjoint (D t) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext_on hd ?_
  rintro _ ⟨i,rfl⟩
  refine ext_generators hd fun j => ?_
  rw [ContinuousLinearMap.adjoint_inner_left,(hD t ht).2,(hD t ht).2]
  exact (shifted_inner hi hs hv i j t ht).symm

include hd hD in
lemma semigroup : (∀ v, D 0 v = v) ∧
    ∀ t ≥ 0, ∀ u ≥ 0, ∀ v, D (t+u) v = D t (D u v) := by
  constructor
  · have h : D 0 = ContinuousLinearMap.id ℂ H := by
      refine ContinuousLinearMap.ext_on hd ?_
      rintro _ ⟨i,rfl⟩
      rw [(hD 0 le_rfl).2,shifted_zero]
      rfl
    rw [h]; exact fun _ => rfl
  intro t ht u hu
  have h : D (t+u) = (D t).comp (D u) := by
    refine ContinuousLinearMap.ext_on hd ?_
    rintro _ ⟨i,rfl⟩
    rw [(hD _ (add_nonneg ht hu)).2,ContinuousLinearMap.comp_apply,(hD u hu).2,
      shifted_eq hu,(D t).map_smul_of_tower,(hD t ht).2,shifted_twice _ _ _ ht hu]
  exact fun v => DFunLike.congr_fun h v

include hi hs hv hD in
lemma continuous_generator (x : Tuple) : ContinuousOn (fun t => D t (V x)) (Ici 0) := by
  let f (t : ℝ) := D t (V x)
  have hh (s t : ℝ) (ha : 0 ≤ s) (hb : 0 ≤ t) :
      ⟪f s,f t⟫_ℂ = (scaled S Δ x x (Real.exp (-(s+t))) : ℂ) := by
    unfold f
    rw [(hD _ ha).2,(hD _ hb).2,double_inner hi hs hv _ _ ha hb]
  have hc {u v : ℝ → ℝ} (hu : Continuous u) (hu' : ∀ t ≥ 0, 0 ≤ u t)
      (hw : Continuous v) (hw' : ∀ t ≥ 0, 0 ≤ v t) :
      ContinuousOn (fun t => RCLike.re ⟪f (u t),f (v t)⟫_ℂ) (Ici 0) := by
    have h := (scaled_continuous hs Δ x x).comp
      ((hu.add hw).neg.rexp.continuousOn (s := Ici 0)) (fun t ht =>
        radius_mem (add_nonneg (hu' t ht) (hw' t ht)))
    exact h.congr fun t ht => by rw [hh _ _ (hu' t ht) (hw' t ht)]; rfl
  intro t ht
  have hx : ContinuousOn (fun u => ‖f u - f t‖^2) (Ici 0) := by
    simp_rw [norm_sub_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact ((hc continuous_id (fun _ h => h) continuous_id (fun _ h => h)).sub
      (continuousOn_const.mul
        (hc continuous_id (fun _ h => h) continuous_const (fun _ _ => ht)))).add continuousOn_const
  have h := (hx.sqrt t ht).tendsto
  simp only [Real.sqrt_sq (norm_nonneg _),sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,Real.sqrt_zero] at h
  exact tendsto_iff_norm_sub_tendsto_zero.mpr h

include hi hs hd hv hD in
theorem strong (v : H) : ContinuousOn (fun t => D t v) (Ici 0) := by
  have hh (w : H) (hw : w ∈ Submodule.span ℂ (range V)) :
      ContinuousOn (fun t => D t w) (Ici 0) := by
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x,rfl⟩ := h
      exact continuous_generator hi hs hv hD x
    | zero => simp only [map_zero]; exact continuousOn_const
    | add _ _ _ _ h k => simp only [map_add]; exact h.add k
    | smul _ _ _ h => simp only [map_smul]; exact continuousOn_const.smul h
  intro t ht
  refine Metric.continuousWithinAt_iff.mpr fun ε he => ?_
  obtain ⟨w,hw,hw'⟩ := hd.exists_dist_lt v (by positivity : 0 < ε/3)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousWithinAt_iff.mp (hh w hw t ht) (ε/3) (by positivity)
  have he' (s : ℝ) (hs : 0 ≤ s) : dist (D s v) (D s w) < ε/3 := by
    rw [dist_eq_norm,← map_sub]
    exact ((D s).le_opNorm _).trans_lt ((mul_le_of_le_one_left (norm_nonneg _)
      (hD s hs).1).trans_lt (by rwa [← dist_eq_norm]))
  refine ⟨δ,hδ,fun u hu hut => ?_⟩
  have h₁ := he' u hu
  have h₂ := he' t ht
  have h₃ := hδ' hu hut
  rw [dist_comm] at h₂
  exact (dist_triangle4 _ (D u w) (D t w) _).trans_lt (by linarith)

include hd hv in
lemma sign_action [CompleteSpace H] (hodd : ∀ n, Odd n → ∀ x ∈ Conf (Fin n) R3, S n x = 0) :
    ∃ F : H ≃ₗᵢ[ℂ] H, ∀ x, F (V x) = ((-1:ℂ)^x.n) • V x := by
  let W (x : Tuple) := ((-1:ℂ)^x.n) • V x
  refine extend_unitary V W hd (hd.mono ?_) ?_
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    have hw := Submodule.smul_mem (Submodule.span ℂ (range W)) ((-1:ℂ)^x.n)
      (Submodule.subset_span (mem_range_self x))
    have hp : Even (x.n+x.n) := ⟨x.n,rfl⟩
    simpa only [W,smul_smul,← pow_add,hp.neg_one_pow,one_smul] using! hw
  · intro x y
    simp only [W,inner_smul_left,inner_smul_right,map_pow,map_neg,map_one,← mul_assoc,
      ← pow_add,hv]
    rcases Nat.even_or_odd (x.n+y.n) with h|h
    · rw [add_comm y.n,h.neg_one_pow,one_mul]
    · have hc : Fin.append (J ∘ x.x) y.x ∈ Conf (Fin (x.n+y.n)) R3 := by
        simpa [joined] using joined_conf x y (r := 1) ⟨one_pos,le_rfl⟩
      rw [kernel,hodd _ h _ hc,mul_zero,Complex.ofReal_zero,mul_zero]

include hi hs hd hv in
lemma rotation_action [CompleteSpace H] (A : R3 ≃ₗᵢ[ℝ] R3) :
    ∃ U : H ≃ₗᵢ[ℂ] H, ∀ x, U (V x) = V (rotate A x) := by
  refine extend_unitary V (fun x => V (rotate A x)) hd (hd.mono ?_) ?_
  · apply Submodule.span_mono
    rintro _ ⟨x,rfl⟩
    refine ⟨rotate A.symm x,?_⟩
    apply congrArg V
    cases x
    unfold rotate
    congr 1
    funext i; simp
  · intro x y
    have hc : Fin.append (J ∘ x.x) y.x ∈ Conf (Fin (x.n+y.n)) R3 := by
      simpa [joined] using joined_conf x y (r := 1) ⟨one_pos,le_rfl⟩
    have he := euclidean hi hs _ A 0 _ hc
    have hA : (fun i => A (Fin.append (J ∘ x.x) y.x i) + 0) =
        Fin.append (J ∘ (A ∘ x.x)) (A ∘ y.x) := by
      funext i
      cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right,add_zero,
        Function.comp_apply,J_map]
    rw [hA] at he
    rw [hv,hv]
    congr 1
    change _ = (∏ i : Fin x.n, ‖A (x.x i)‖^(-2*Δ)) *
      S (x.n+y.n) (Fin.append (J ∘ (A ∘ x.x)) (A ∘ y.x))
    simp only [A.norm_map,he,kernel]

theorem quantization [IsProbabilityMeasure ν] (hpos : ReflectionPositive ν)
    (hΔ : 0 < Δ) (hi : IsScaleInvariantField Δ ν) (hs : HasPointwiseCorrelations ν S)
    (hb : NearestNeighborBound Δ S) (hc : GloballyConformal Δ S)
    (hf : Point.Invariant ν Point.flipTest) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (V : Tuple → H) (D : ℝ → H →L[ℂ] H)
      (R : (R3 ≃ₗᵢ[ℝ] R3) → H ≃ₗᵢ[ℂ] H) (F : H ≃ₗᵢ[ℂ] H),
        Realizes Δ S V D R F := by
  have hk := Radial.kernel_positive hc (points_positive hi hs hpos)
  obtain ⟨H,h₁,h₂,h₃,V,hd,hv⟩ := realize_kernel (fun x y => (kernel Δ S x y : ℂ)) hk
  have ho (n) (hn : Odd n) (x) (hx : x ∈ Conf (Fin n) R3) := odd_vanish hs hf hn hx
  obtain ⟨F,hF⟩ := sign_action hd hv ho
  choose R hR using rotation_action hi hs hd hv
  obtain ⟨D,hD⟩ := dilations hi hs hv hΔ hb (empty_value hs)
    (fun x => ho 1 odd_one x (fun _ _ _ => Subsingleton.elim ..)) hd
  refine ⟨H,h₁,h₂,h₃,V,D,R,F,hd,hv,hF,hR,strong hi hs hd hv hD,
    fun t ht => ⟨selfadjoint hi hs hd hv hD _ ht,(hD _ ht).1,fun x hr => ?_⟩,
    semigroup hd hD⟩
  rw [(hD t ht).2,shifted_eq ht]

end
end ConformalQFT.Radial
