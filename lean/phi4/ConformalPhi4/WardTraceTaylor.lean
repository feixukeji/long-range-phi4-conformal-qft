import ConformalPhi4.WardTraceMollify

/-! Spatial Taylor bounds on the closed block, directly from the weak jet. -/
open MeasureTheory Filter Topology Metric
open scoped ContDiff Convolution InnerProductSpace ENNReal
namespace ConformalPhi4.BMS.Spatial
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} (φ : Field σ hσ X) (x : X)

lemma tube {l : Blk} {y z : E3} (hy : y ∈ cubeInterior l) (hz : z ∈ cubeInterior l) :
    ∃ δ > 0, ∀ w ∈ segment ℝ z y, closedBall w δ ⊆ cubeInterior l := by
  have hc : Convex ℝ (cubeInterior l) := convex_pi fun _ _ => convex_Ioo _ _
  have hk : IsCompact (segment ℝ z y) := by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ,hδ,h⟩ := hk.exists_cthickening_subset_open (cubeInterior_open _) (hc.segment_subset hz hy)
  exact ⟨δ,hδ,fun w hw u hu => h (mem_cthickening_of_dist_le u w δ _ hw hu)⟩

private lemma interior_lip (a : Low) (b : Fin 3 → Low)
    (h : ∀ i, IsPartial (loc φ x a) (loc φ x (b i)) i (cubeInterior x.val))
    {y z : E3} (hy : y ∈ cubeInterior x.val) (hz : z ∈ cubeInterior x.val) :
    |fieldTrace φ x a y - fieldTrace φ x a z| ≤ 3 * directionNorm σ hσ X φ * ‖y-z‖ := by
  obtain ⟨δ,hδ,hD⟩ := tube hy hz
  refine le_of_tendsto (((smooth_limit φ x hδ a hy).sub (smooth_limit φ x hδ a hz)).abs)
    (Eventually.of_forall fun n => ?_)
  have hs : δ / (n+1:ℝ) ≤ δ := div_le_self hδ.le (by simp)
  refine grad_lip (convex_segment z y) _ (apply_nonneg _ _) ?_
    (right_mem_segment _ _ _) (left_mem_segment _ _ _)
  intro u hu j
  rw [smooth_partial φ x _ (h j) ((closedBall_subset_closedBall hs).trans (hD u hu))]
  exact smooth_bound _ _ _ _ _

lemma close_pair {l : Blk} {f g : E3 × E3 → ℝ}
    (hf : ContinuousOn f (cube l.pos ×ˢ cube l.pos)) (hg : ContinuousOn g (cube l.pos ×ˢ cube l.pos))
    (h : ∀ y ∈ cubeInterior l, ∀ z ∈ cubeInterior l, f (y,z) ≤ g (y,z))
    {y z : E3} (hy : y ∈ cube l.pos) (hz : z ∈ cube l.pos) : f (y,z) ≤ g (y,z) := by
  have he : closure (cubeInterior l ×ˢ cubeInterior l) = cube l.pos ×ˢ cube l.pos := by
    rw [closure_prod_eq,closure_cubeInterior]
  exact le_on_closure (s := cubeInterior l ×ˢ cubeInterior l) (f := f) (g := g)
    (fun p hp => h p.1 hp.1 p.2 hp.2) (he.symm ▸ hf) (he.symm ▸ hg)
    (he.symm ▸ Set.mk_mem_prod hy hz)

theorem trace_lip (a : Low) (b : Fin 3 → Low)
    (h : ∀ i, IsPartial (loc φ x a) (loc φ x (b i)) i (cubeInterior x.val))
    {y z : E3} (hy : y ∈ cube x.val.pos) (hz : z ∈ cube x.val.pos) :
    |fieldTrace φ x a y - fieldTrace φ x a z| ≤ 3 * directionNorm σ hσ X φ * ‖y-z‖ := by
  have hc := ((fieldHasTraces φ).1 x a).1
  refine close_pair (l := x.val) (f := fun p => |fieldTrace φ x a p.1 - fieldTrace φ x a p.2|)
    (g := fun p => 3 * directionNorm σ hσ X φ * ‖p.1-p.2‖) ?_ (by fun_prop)
      (fun _ hy _ hz => interior_lip φ x a b h hy hz) hy hz
  exact ((hc.comp continuousOn_fst (fun p hp => hp.1)).sub
    (hc.comp continuousOn_snd (fun p hp => hp.2))).abs

theorem value_lip {y z : E3} (hy : y ∈ cube x.val.pos) (hz : z ∈ cube x.val.pos) :
    |fieldTrace φ x (zeroIndex 2) y - fieldTrace φ x (zeroIndex 2) z| ≤
      3 * directionNorm σ hσ X φ * ‖y-z‖ :=
  trace_lip φ x _ first (weak_first φ x) hy hz

theorem first_lip (i : Fin 3) {y z : E3} (hy : y ∈ cube x.val.pos) (hz : z ∈ cube x.val.pos) :
    |fieldTrace φ x (first i) y - fieldTrace φ x (first i) z| ≤
      3 * directionNorm σ hσ X φ * ‖y-z‖ :=
  trace_lip φ x _ (second i) (weak_second φ x i) hy hz

private lemma smooth_taylor {r : ℝ} (hr : 0 < r) (y z : E3)
    (ht : ∀ u ∈ segment ℝ z y, closedBall u r ⊆ cubeInterior x.val) :
    let f := smooth φ x hr (zeroIndex 2)
    |(f:E3 → ℝ) y - (f:E3 → ℝ) z -
      ∑ j, (smooth φ x hr (first j) : E3 → ℝ) z * (y j-z j)| ≤
      9 * directionNorm σ hσ X φ * ‖y-z‖^2 := by
  intro f
  let b := directionNorm σ hσ X φ
  have hb : 0 ≤ b := apply_nonneg _ _
  have h₀ (u) (hu : u ∈ segment ℝ z y) (i) :
      (pd i f : E3 → ℝ) u = (smooth φ x hr (first i) : E3 → ℝ) u :=
    smooth_partial φ x hr (weak_first φ x i) (ht _ hu)
  have hz := left_mem_segment ℝ z y
  have h₁ (u) (hu : u ∈ segment ℝ z y) (i) :
      |(pd i (f-aff f z) : E3 → ℝ) u| ≤ 3*b*‖y-z‖ := by
    rw [map_sub,pd_aff]
    change |(pd i f : E3 → ℝ) u - (pd i f : E3 → ℝ) z| ≤ _
    rw [h₀ u hu,h₀ z hz]
    have hu' : ‖u-z‖ ≤ ‖y-z‖ := by
      rw [← dist_eq_norm,← dist_eq_norm,dist_comm y z]
      exact segment_subset_closedBall_left _ _ hu
    refine (grad_lip (convex_segment z y) _ hb ?_ hu hz).trans
      (mul_le_mul_of_nonneg_left hu' (by positivity))
    intro w hw j
    rw [smooth_partial φ x hr (weak_second φ x i j) (ht _ hw)]
    exact smooth_bound _ _ _ _ _
  have hh := grad_lip (convex_segment z y) _ (by positivity) h₁ (right_mem_segment _ _ _) hz
  have he (w : E3) : (aff f z : E3 → ℝ) w =
      (f:E3 → ℝ) z + ∑ j, (smooth φ x hr (first j) : E3 → ℝ) z * (w j-z j) := by
    simp [aff,Fin.sum_univ_three,h₀ _ hz]
  change |(f:E3 → ℝ) y - (aff f z : E3 → ℝ) y -
    ((f:E3 → ℝ) z - (aff f z : E3 → ℝ) z)| ≤ _ at hh
  rw [he,he] at hh
  simp only [sub_self,mul_zero,Finset.sum_const_zero,add_zero,sub_zero,← sub_sub] at hh
  exact hh.trans_eq (by unfold b; ring)


theorem value_taylor {y z : E3} (hy : y ∈ cube x.val.pos) (hz : z ∈ cube x.val.pos) :
    |fieldTrace φ x (zeroIndex 2) y - fieldTrace φ x (zeroIndex 2) z -
      ∑ j, fieldTrace φ x (first j) z * (y j - z j)| ≤
      9 * directionNorm σ hσ X φ * ‖y-z‖^2 := by
  let C := cube x.val.pos
  have hf (a) : ContinuousOn (fun p : E3 × E3 => fieldTrace φ x a p.1) (C ×ˢ C) :=
    ((fieldHasTraces φ).1 x a).1.comp continuousOn_fst (fun _ hp => hp.1)
  have hg (a) : ContinuousOn (fun p : E3 × E3 => fieldTrace φ x a p.2) (C ×ˢ C) :=
    ((fieldHasTraces φ).1 x a).1.comp continuousOn_snd (fun _ hp => hp.2)
  refine close_pair (l := x.val)
    (f := fun p => |fieldTrace φ x (zeroIndex 2) p.1 - fieldTrace φ x (zeroIndex 2) p.2 -
      ∑ j, fieldTrace φ x (first j) p.2 * (p.1 j-p.2 j)|)
    (g := fun p => 9 * directionNorm σ hσ X φ * ‖p.1-p.2‖^2) ?_ (by fun_prop) ?_ hy hz
  · exact (((hf _).sub (hg _)).sub (continuousOn_finsetSum _ fun j _ =>
      (hg _).mul (by fun_prop))).abs
  intro y hy z hz
  obtain ⟨δ,hδ,hD⟩ := tube hy hz
  have hh (n : ℕ) := smooth_taylor φ x (by positivity : 0 < δ/(n+1:ℝ)) y z
    (fun u hu => (closedBall_subset_closedBall (div_le_self hδ.le (by simp))).trans (hD u hu))
  have hv (j : Fin 3) := (smooth_limit φ x hδ (first j) hz).mul_const (y j-z j)
  have ha := (smooth_limit φ x hδ (zeroIndex 2) hy).sub (smooth_limit φ x hδ (zeroIndex 2) hz)
  simp only [Fin.sum_univ_three] at hh ⊢
  exact le_of_tendsto ((ha.sub (((hv 0).add (hv 1)).add (hv 2))).abs) (Eventually.of_forall hh)

end
end ConformalPhi4.BMS.Spatial
