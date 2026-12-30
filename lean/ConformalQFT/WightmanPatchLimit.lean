import ConformalQFT.WightmanPatch

/-! Continuity of compact pairings at fixed height, and commutation
of the two boundary procedures for a deformation of holomorphic maps. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1250000
attribute [local instance] sites_haar
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {n p : ℕ} {K : Set (Sites n)} {C t : ℝ} {F : Points n → H}

omit [CompleteSpace H] in
lemma compact_value_limit {G : ℝ → Sites n → H} {s : ℝ} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∀ᶠ p in 𝓝 (s,x), ContinuousAt (Function.uncurry G) p) (f : PatchTest K) :
    ContinuousAt (fun r => ∫ x, f.val x • G r x) s := by
  have hm (x) (hx : x ∈ K) : ContinuousAt (G s) x :=
    (h x hx).self_of_nhds.comp (f := fun y => (s,y)) (by fun_prop)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (show ContinuousOn (G s) K from fun x hx => (hm x hx).continuousWithinAt)
  have h₁ : ∀ᶠ r in 𝓝 s, ∀ x ∈ K,
      ContinuousAt (Function.uncurry G) (r,x) ∧ ‖G r x‖ < B+1 := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    exact (h x hx).and ((h x hx).self_of_nhds.norm.eventually
      (gt_mem_nhds ((hB _ hx).trans_lt (lt_add_one B))))
  refine continuousAt_of_dominated ?_ ?_ (f.val.integrable.norm.mul_const (B+1)) ?_
  · filter_upwards [h₁] with r hr
    exact (compact_pairing (patch_compact hK f) (fun x hx =>
      (hr _ (f.property hx)).1.comp (f := fun y => (r,y)) (by fun_prop))).aestronglyMeasurable
  · filter_upwards [h₁] with r hr
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ K
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hr x hx).2.le (norm_nonneg _)
    simp [image_eq_zero_of_notMem_tsupport (mt (@f.property x) hx)]
  refine ae_of_all _ fun x => ?_
  by_cases hx : x ∈ K
  · exact continuousAt_const.smul ((h _ hx).self_of_nhds.comp (f := fun r => (r,x)) (by fun_prop))
  simp only [image_eq_zero_of_notMem_tsupport (mt (@f.property x) hx),zero_smul]
  exact continuousAt_const

lemma patch_at_zero (hK : IsCompact K) (h : controlled F K p C)
    (h₀ : ∀ x ∈ K, AnalyticAt ℂ F (realSites x)) (f : PatchTest K) :
    patchLimit F f = ∫ x, f.val x • F (realSites x) := by
  have hz (x : Sites n) : plane (height 0) x = realSites x := by simp [plane_eq,height]
  have h₁ : ContinuousAt (patchValue F f) 0 := by
    refine compact_value_limit (G := fun t x => F (plane (height t) x)) hK ?_ f
    intro x hx
    have ha : AnalyticAt ℂ F (verticalPoint (0,x)) := by rw [verticalPoint,hz]; exact h₀ _ hx
    filter_upwards [(verticalPoint_cont.tendsto _).eventually ha.eventually_analyticAt] with y hy
    exact hy.continuousAt.comp (f := verticalPoint) (x := y) verticalPoint_cont.continuousAt
  refine (tendsto_nhds_unique (patch_limit hK h f)
    (h₁.tendsto.mono_left nhdsWithin_le_nhds)).trans ?_
  simp only [patchValue,pairAt,hz]

lemma deform_limit {G : ℝ → Points n → H} (hK : IsCompact K)
    (h : ∀ s ∈ Icc (0:ℝ) 1, controlled (G s) K p C)
    (h₀ : ∀ s ∈ Ioc (0:ℝ) 1, ∀ x ∈ K, AnalyticAt ℂ (G s) (realSites x))
    (hc : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x ∈ K, ∀ᶠ q in 𝓝 ((0:ℝ),x),
      ContinuousAt (fun y : ℝ × Sites n => G y.1 (plane (height t) y.2)) q)
    (f : PatchTest K) :
    Tendsto (fun s => ∫ x, f.val x • G s (realSites x)) (𝓝[>] 0) (𝓝 (patchLimit (G 0) f)) := by
  have hg : ∀ᶠ s in 𝓝[>] (0:ℝ), controlled (G s) K p C :=
    Jet.near.mono fun _ hs => h _ (Ioc_subset_Icc_self hs)
  have ht (t) (ht : t ∈ Ioc (0:ℝ) 1) (g : PatchTest K) :
      Tendsto (fun s => patchValue (G s) g t) (𝓝[>] 0) (𝓝 (patchValue (G 0) g t)) :=
    (compact_value_limit (G := fun s x => G s (plane (height t) x)) hK
      (hc t ht) g).tendsto.mono_left nhdsWithin_le_nhds
  refine (patch_exchange hK (h 0 (left_mem_Icc.mpr zero_le_one)) hg ht f).congr' ?_
  exact Jet.near.mono fun s hs => patch_at_zero hK (h s (Ioc_subset_Icc_self hs)) (h₀ s hs) f

end
end ConformalQFT.Spacetime.Wick
