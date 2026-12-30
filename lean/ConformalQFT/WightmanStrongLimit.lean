import ConformalQFT.WightmanTube

/-! Strong limits from pointwise limits on the regular spectrum. The
character formula for the norm of a difference also gives uniqueness
when two different approximations have the same multiplier. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Spectral
noncomputable section
set_option maxHeartbeats 1100000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {s : Set (Op H)} {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {A B : ι → bicomm s}

theorem tendsto_dist [MeasurableSpace (Characters s)] [BorelSpace (Characters s)]
    {v : H} {μ : Measure (Characters s)} [IsFiniteMeasure μ] (hμ : Rep s v μ)
    (ha : ∀ i, ‖(A i).val‖ ≤ 1) (hb : ∀ i, ‖(B i).val‖ ≤ 1)
    (he : ∀ᵐ χ ∂μ, Tendsto (fun i => χ (A i) - χ (B i)) l (𝓝 0)) :
    Tendsto (fun i => dist ((A i).val v) ((B i).val v)) l (𝓝 0) := by
  have ht : Tendsto (fun i => ∫ χ, ‖χ (A i-B i)‖^2 ∂μ) l (𝓝 0) := by
    rw [← integral_zero (μ := μ) (G := ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2^2)
      (Eventually.of_forall fun i => ((continuous_eval _).norm.pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun i => ae_of_all _ fun χ => ?_) (integrable_const _) ?_
    · rw [Real.norm_of_nonneg (sq_nonneg _),map_sub]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      exact (norm_sub_le ..).trans ((add_le_add ((eval_le χ _).trans (ha i))
        ((eval_le χ _).trans (hb i))).trans (by norm_num))
    filter_upwards [he] with χ h
    simpa only [map_sub,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using h.norm.pow 2
  simp_rw [hμ.norm_sq] at ht
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,dist_eq_norm] using! ht.sqrt

theorem strong_limit {A : ℕ → bicomm s} (ha : ∀ n, ‖(A n).val‖ ≤ 1)
    (h : ∀ v : H, ∃ (_ : MeasurableSpace (Characters s)) (_ : BorelSpace (Characters s))
      (μ : Measure (Characters s)), IsFiniteMeasure μ ∧ Rep s v μ ∧
      ∀ᵐ χ ∂μ, ∃ a, Tendsto (fun n => χ (A n)) atTop (𝓝 a)) :
    ∃ U : Op H, ‖U‖ ≤ 1 ∧ ∀ v, Tendsto (fun n => (A n).val v) atTop (𝓝 (U v)) := by
  have hv (v : H) : CauchySeq (fun n => (A n).val v) := by
    obtain ⟨_,_,μ,hμ,hr,ht⟩ := h v
    rw [cauchySeq_iff_tendsto_dist_atTop_0,← prod_atTop_atTop_eq]
    refine tendsto_dist (A := fun p : ℕ × ℕ => A p.1) (B := fun p : ℕ × ℕ => A p.2) hr
      (fun _ => ha _) (fun _ => ha _) ?_
    filter_upwards [ht] with χ he
    obtain ⟨a,h₁⟩ := he
    simpa only [sub_self,Function.comp_def] using
      (h₁.comp (tendsto_fst (g := atTop (α := ℕ)))).sub (h₁.comp tendsto_snd)
  choose u hu using fun v => cauchySeq_tendsto_of_complete (hv v)
  have hb (v : H) : ‖u v‖ ≤ 1 * ‖v‖ := le_of_tendsto (hu v).norm
    (Eventually.of_forall fun n => (A n).val.le_of_opNorm_le (ha n) _)
  let U : H →ₗ[ℂ] H := {
    toFun := u
    map_add' v w := tendsto_nhds_unique (hu (v+w))
      (by simpa only [map_add] using (hu v).add (hu w))
    map_smul' c v := tendsto_nhds_unique (hu (c • v))
      (by simpa only [map_smul,RingHom.id_apply] using (hu v).const_smul c) }
  exact ⟨U.mkContinuous 1 hb,U.mkContinuous_norm_le zero_le_one hb,hu⟩

omit [CompleteSpace H] in
lemma op_limit_apply {X : Type} {l : Filter X} {A : X → Op H} {a : Op H} {v : X → H} {w : H}
    (h : ∀ y, Tendsto (fun x => A x y) l (𝓝 (a y)))
    (hb : ∀ᶠ x in l, ‖A x‖ ≤ 1) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun x => A x (v x)) l (𝓝 (a w)) := by
  refine (h w).congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (show Tendsto (fun x => dist w (v x)) l (𝓝 0) by
      simpa using (tendsto_const_nhds (x := w)).dist hv))
  filter_upwards [hb] with x hx
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact ((A x).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hx)

end
end ConformalQFT.Spacetime.Spectral
