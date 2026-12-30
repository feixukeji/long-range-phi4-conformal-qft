import ConformalPhi4.TheoremDCutLaw
import ConformalPhi4.PremiseGaussian

/-! Periodization of compactly supported paths and Hilbert-space kernels. -/

open MeasureTheory Filter Topology Finset
open scoped ContDiff InnerProductSpace
open ConformalPhi4.Tiling ConformalPhi4.Lattice
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section

abbrev Grid := Fin 3 → ℤ

def move (a : ℝ) (z : Grid) : E3 := WithLp.ofLp (shift a z)

lemma shift_add (a : ℝ) (z w : Grid) : shift a (z+w) = shift a z + shift a w := by
  ext i
  change a * ((z i + w i : ℤ) : ℝ) = a * (z i : ℝ) + a * (w i : ℝ)
  push_cast; ring

lemma move_add (a : ℝ) (z w : Grid) : move a (z+w) = move a z + move a w := by
  rw [move,shift_add]; rfl

variable {a : ℝ} {H : Type*} [NormedAddCommGroup H]

/-- A common finite set of lattice images works throughout the ball of radius one. -/
lemma finite_images (ha : 0 < a) {k : E3 → H} (hk : HasCompactSupport k) (x : E3) :
    ∃ s : Finset Grid, ∀ z ∉ s, ∀ y ∈ Metric.ball x 1, k (y + move a z) = 0 := by
  obtain ⟨b,hb⟩ := (Metric.isBounded_iff_subset_closedBall (0:E3)).mp hk.isCompact.isBounded
  obtain ⟨n,hn⟩ := exists_nat_gt ((b+1+‖x‖)/a)
  refine ⟨box 0 n,fun z hz y hy => ?_⟩
  by_contra h
  have hm : ‖y+move a z‖ ≤ b := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using
      hb (subset_tsupport k (show y+move a z ∈ Function.support k from h))
  have hxy : ‖y‖ < 1+‖x‖ := by
    rw [← dist_zero_right y,← dist_zero_right x]
    exact (dist_triangle y x 0).trans_lt (add_lt_add_left (Metric.mem_ball.mp hy) _)
  have hmv : ‖move a z‖ ≤ b+1+‖x‖ := by
    have hu := norm_sub_le (y + move a z) y
    rw [add_sub_cancel_left] at hu; linarith
  have hi (i) : |(z i : ℝ)| < n := by
    have hd : ‖a * (z i:ℝ)‖ ≤ b+1+‖x‖ := (norm_le_pi_norm (move a z) i).trans hmv
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos ha,mul_comm,← le_div_iff₀ ha] at hd
    exact hd.trans_lt hn
  apply hz; apply mem_box.mpr; intro i
  rw [Pi.zero_apply, sub_zero]; exact_mod_cast (hi i).le

def images (a : ℝ) (k : E3 → H) (x : E3) := ∑' z : Grid, k (x + move a z)

lemma images_periodic (a : ℝ) (k : E3 → H) (x : E3) (z : Grid) :
    images a k (x + move a z) = images a k x := by
  unfold images
  simp only [add_assoc,← move_add]
  exact (Equiv.addLeft z).tsum_eq (fun w => k (x+move a w))

lemma images_smooth (ha : 0 < a) (φ : Sm) (hφ : HasCompactSupport (φ : E3 → ℝ)) :
    ContDiff ℝ ∞ (images a (φ : E3 → ℝ)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨s,hs⟩ := finite_images ha hφ x
  have h : ContDiff ℝ ∞ (fun y => ∑ z ∈ s, (φ:E3 → ℝ) (y+move a z)) :=
    ContDiff.sum fun z _ => (sm φ).comp (contDiff_id.add contDiff_const)
  refine h.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  exact tsum_eq_sum fun z hz => hs z hz y hy

variable [InnerProductSpace ℝ H]
/-- Regroup the two image sums by relative displacement, retaining the same noise cell. -/
theorem inner_images (ha : 0 < a) {k : E3 → H} (hk : HasCompactSupport k) (x y : E3) :
    ⟪images a k x, images a k y⟫_ℝ =
      ∑' d : Grid, ∑' z : Grid, ⟪k (x + move a d + move a z), k (y + move a z)⟫_ℝ := by
  obtain ⟨s,hs⟩ := finite_images ha hk x
  obtain ⟨t,ht⟩ := finite_images ha hk y
  have hx (z) (hz : z ∉ s) := hs z hz x (Metric.mem_ball_self zero_lt_one)
  have hy (z) (hz : z ∉ t) := ht z hz y (Metric.mem_ball_self zero_lt_one)
  let f := fun p : Grid × Grid => ⟪k (x + move a p.1), k (y + move a p.2)⟫_ℝ
  have hf (p) (hp : p ∉ s ×ˢ t) : f p = 0 := by
    by_cases h : p.1 ∈ s
    · simp [f,hy _ (fun e => hp (mem_product.mpr ⟨h,e⟩))]
    · simp [f,hx _ h]
  have he : ⟪images a k x, images a k y⟫_ℝ = ∑' p, f p := by
    rw [images,images,tsum_eq_sum hx,tsum_eq_sum hy,tsum_eq_sum hf,sum_product,sum_inner]
    simp only [inner_sum,f]
  let e : Grid × Grid ≃ Grid × Grid :=
    (Equiv.prodComm Grid Grid).trans ((Equiv.prodShear (Equiv.refl Grid)
      (fun z => Equiv.addRight z)).trans (Equiv.prodComm Grid Grid))
  have hsum : Summable (fun p => f (e p)) := e.summable_iff.mpr (summable_of_ne_finset_zero hf)
  rw [he, ← e.tsum_eq f, hsum.tsum_prod]
  simp only [add_assoc,← move_add]
  rfl

end
end ConformalPhi4.Flow.FC.DCutoff
