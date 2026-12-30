import ConformalQFT.WightmanWordNorm

/-! Strong continuity of motions by the ordinary two-point function.
Only local integrability and the compact support of each individual
test are needed. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1300000
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {V : Word → H}

omit [IsProbabilityMeasure ν] in
private lemma field_test_limit (hc : HasPointwiseCorrelations ν S) {f : ℝ → Test} (t : ℝ)
    (hf : ∀ x, Tendsto (fun u => f u x) (𝓝 t) (𝓝 0))
    {B : ℝ} {K : Set R3} (hK : IsCompact K)
    (hb : ∀ᶠ u in 𝓝 t, ∀ x, ‖f u x‖ ≤ B ∧ (f u x ≠ 0 → x ∈ K)) :
    Tendsto (fun u => ∫ φ, (φ (f u))^2 ∂ν) (𝓝 t) (𝓝 0) := by
  let G (u : ℝ) (x : Fin 2 → R3) := (f u (x 0) * f u (x 1)) * S 2 x
  let D := Set.univ.pi (fun _ : Fin 2 => K)
  have hD : IsCompact D := isCompact_univ_pi fun _ => hK
  have hi (u : ℝ) : Integrable (G u) := by
    simpa [G,Fin.prod_univ_two] using hc.integrable 2 (fun _ => f u)
  have he (u : ℝ) : (∫ φ, (φ (f u))^2 ∂ν) = ∫ x, G u x := by
    simpa [sq,G,Fin.prod_univ_two] using hc.moment 2 (fun _ => f u)
  simp_rw [he]
  have hI := ((UV.local_densities hc 2).integrableOn_isCompact hD).norm.const_mul (B*B)
  have hI' := (integrable_indicator_iff hD.measurableSet).mpr hI
  rw [← integral_zero (α := Fin 2 → R3) (G := ℝ) (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun u => (hi u).aestronglyMeasurable) ?_ hI' (ae_of_all _ fun x => ?_)
  · filter_upwards [hb] with u hu
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ D
    · unfold G
      rw [Set.indicator_of_mem hx,norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hu _).1 (hu _).1 (norm_nonneg _) ((norm_nonneg _).trans (hu (x 0)).1))
        (norm_nonneg _)
    rw [Set.indicator_of_notMem hx]
    have hz : f u (x 0) * f u (x 1) = 0 := by
      by_contra hn
      apply hx
      intro i _
      fin_cases i
      · exact (hu _).2 (left_ne_zero_of_mul hn)
      exact (hu _).2 (right_ne_zero_of_mul hn)
    simp [G,hz]
  · simpa only [zero_mul] using ((hf (x 0)).mul (hf (x 1))).mul_const (S 2 x)

def RigidCurve (A : ℝ → Rigid) : Prop :=
  Continuous (fun z : ℝ × R3 => A z.1 z.2) ∧ Continuous (fun z : ℝ × R3 => (A z.1).symm z.2)

variable {A : ℝ → Rigid}

omit [IsProbabilityMeasure ν] in
lemma field_move_limit (hc : HasPointwiseCorrelations ν S) (h : RigidCurve A) (t : ℝ)
    {f : Test} (hf : HasCompactSupport f) :
    Tendsto (fun u => ∫ φ, (φ (move (A u) f - move (A t) f))^2 ∂ν) (𝓝 t) (𝓝 0) := by
  let I := Icc (t-1) (t+1)
  have ht : I ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  let K := (fun z : ℝ × R3 => A z.1 z.2) '' (I ×ˢ tsupport f)
  have hK : IsCompact K := (isCompact_Icc.prod hf).image h.1
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport f) from hf).exists_bound_of_continuousOn
    f.continuous.continuousOn
  have hb (x : R3) : ‖f x‖ ≤ |B| := by
    by_cases hx : x ∈ tsupport f
    · exact (hB _ hx).trans (le_abs_self _)
    rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
    exact abs_nonneg _
  refine field_test_limit hc (f := fun u => move (A u) f - move (A t) f) t ?_ (B := |B|+|B|) hK ?_
  · intro x
    have hh : Continuous (fun u => f ((A u).symm x)) :=
      f.continuous.comp (h.2.comp (continuous_id.prodMk continuous_const))
    simpa only [sub_apply,move_apply,sub_self] using
      (hh.tendsto t).sub_const (f ((A t).symm x))
  filter_upwards [ht] with u hu x
  simp only [sub_apply,move_apply]
  refine ⟨(norm_sub_le ..).trans (add_le_add (hb _) (hb _)),fun hn => ?_⟩
  by_cases hx : f ((A u).symm x) = 0
  · have ht' : f ((A t).symm x) ≠ 0 := fun he => hn (by rw [hx,he,sub_self])
    exact ⟨(t,_),⟨mem_of_mem_nhds ht,subset_tsupport _ ht'⟩,(A t).apply_symm_apply x⟩
  exact ⟨(u,_),⟨hu,subset_tsupport _ hx⟩,(A u).apply_symm_apply x⟩

lemma error_limit (hc : HasPointwiseCorrelations ν S) (h : RigidCurve A) (t : ℝ)
    {w : List Test} (hw : supported timePlane.side w) :
    Tendsto (fun u => error ν (carry (A u) w) (carry (A t) w)) (𝓝 t) (𝓝 0) := by
  induction w with
  | nil => simp [error,carry]
  | cons f w ih =>
    have h₁ := field_move_limit hc h t (hw f (by simp)).1
    have h₂ := ih (fun g hg => hw g (List.mem_cons_of_mem _ hg))
    have ht := (h₁.add h₂).const_mul 2
    rw [add_zero,mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => error_nonneg ..) (fun _ => error_cons hc _ _ _ _)

lemma vec_limit {l : Filter ℝ} (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (h : RigidCurve A) (t : ℝ) (w : Word)
    (ht : supported timePlane.side (carry (A t) w.val))
    (hl : l ≤ 𝓝 t) (hs : ∀ᶠ u in l, supported timePlane.side (carry (A u) w.val)) :
    Tendsto (fun u => vec V (carry (A u) w.val)) l (𝓝 (vec V (carry (A t) w.val))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he := (error_limit hc h t w.property).sqrt.mono_left hl
  rw [Real.sqrt_zero] at he
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [hs] with u hu
  rw [vec_eq hu,vec_eq ht]
  exact Real.le_sqrt_of_sq_le (word_norm hi hv _ _)

lemma trans_limit [CompleteSpace H] {l : Filter ℝ} (hi : IsScaleInvariantField Δ ν)
    (hc : HasPointwiseCorrelations ν S) (hv : RealizesWords ν V)
    {a : ℝ → R3} (ha : Continuous a) (t : ℝ) (ht : 0 ≤ a t 0)
    (hl : l ≤ 𝓝 t) (hs : ∀ᶠ u in l, 0 ≤ a u 0) (v : H) :
    Tendsto (fun u => transOp V (a u) v) l (𝓝 (transOp V (a t) v)) := by
  refine strong_at hv.1 (trans_norm ..) (Eventually.of_forall fun _ => trans_norm ..)
    (fun w => ?_) v
  have h : RigidCurve (fun u => shift (a u)) := by
    unfold RigidCurve
    simp only [shift_apply,shift_symm]
    exact ⟨continuous_snd.add (ha.comp continuous_fst),continuous_snd.sub (ha.comp continuous_fst)⟩
  rw [trans_apply hi hv ht]
  refine (vec_limit hi hc hv h t w (shift_side ht w.property) hl
    (hs.mono fun _ hu => shift_side hu w.property)).congr' ?_
  exact hs.mono fun _ hu => (trans_apply hi hv hu w).symm

end
end ConformalQFT.Spacetime.Wick
